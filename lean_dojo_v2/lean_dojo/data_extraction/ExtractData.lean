import Lean
import Lake


open Lean Elab System

set_option maxHeartbeats 2000000  -- 10x the default maxHeartbeats.


instance : ToJson Substring.Raw where
  toJson s := toJson s.toString

instance : ToJson String.Pos.Raw where
  toJson n := toJson n.1

deriving instance Lean.ToJson for String.Pos.Raw
deriving instance ToJson for SourceInfo
deriving instance ToJson for Syntax.Preresolved
deriving instance ToJson for Syntax
deriving instance ToJson for Position


namespace LeanDojo

/--
Trace of a single Expr
-/
structure ExprTrace where
  kind : String
  pretty : String
  data : Json
deriving ToJson

/--
Trace of a single localDecl
-/
structure LocalDeclarationTrace where
  index: Nat  -- local context index (enumeration)
  declType: String  -- either ldecl or cdecl
  fvarId: String  -- free variable ID for matching number to definition, this is done with lctx's fvarIdToDecl
  userName: String  -- user facing name
  type: Json  -- Lean Expr
  kind: String  -- kind of localDecl, see above
  bi: Option String  -- cdecl only: binder info like type, see above
  value: Option Json  -- ldecl only: value of the let expr, e.g. 3
  nondep: Option Bool  -- ldecl only: some ldecls are treated like cdecls internally based on this flag, not sure exactly how important
deriving ToJson

/--
Trace of a single goal
-/
structure GoalTrace where
  index: MVarId  -- enumeration of goals
  lctx: Array LocalDeclarationTrace  -- List of localDecls for this goal, i.e. local context
  target: ExprTrace  -- target expression of this goal
deriving ToJson

/--

The trace of a tactic.
-/
structure TacticTrace where
  stateBefore: String
  stateAfter: String
  -- Added structuredState to trace
  structuredStateBefore: Array GoalTrace  -- JSON proof state at the start of the tactic
  structuredStateAfter: Array GoalTrace  -- JSON proof state at the end of the tactic
  pos: String.Pos.Raw      -- Start position of the tactic.
  endPos: String.Pos.Raw   -- End position of the tactic.
deriving ToJson


/--
The trace of a premise.
-/
structure PremiseTrace where
  fullName: String            -- Fully-qualified name of the premise.
  defPos: Option Position     -- Where the premise is defined.
  defEndPos: Option Position
  modName: String             -- In which module the premise is defined.
  defPath: String             -- The path of the file where the premise is defined.
  pos: Option Position        -- Where the premise is used.
  endPos: Option Position
deriving ToJson


/--
The trace of a Lean file.
-/
structure Trace where
  commandASTs : Array Syntax    -- The ASTs of the commands in the file.
  tactics: Array TacticTrace    -- All tactics in the file.
  premises: Array PremiseTrace  -- All premises in the file.
deriving ToJson


abbrev TraceM := StateT Trace MetaM


namespace Logging
private def logDebug (msg : String) : IO Unit := do
  if (← IO.getEnv "LEAN_DOJO_DEBUG").isSome then
    IO.eprintln s!"DEBUG: {msg}"

end Logging


namespace Pp


private def addLine (s : String) : String :=
  if s.isEmpty then s else s ++ "\n"


-- Similar to `Meta.ppGoal` but uses String instead of Format to make sure local declarations are separated by "\n".
private def ppGoal (mvarId : MVarId) : MetaM String := do
  match (← getMCtx).findDecl? mvarId with
  | none          => return "unknown goal"
  | some mvarDecl =>
    let indent         := 2
    let lctx           := mvarDecl.lctx
    let lctx           := lctx.sanitizeNames.run' { options := (← getOptions) }
    Meta.withLCtx lctx mvarDecl.localInstances do
      -- The followint two `let rec`s are being used to control the generated code size.
      -- Then should be remove after we rewrite the compiler in Lean
      let rec pushPending (ids : List Name) (type? : Option Expr) (s : String) : MetaM String := do
        if ids.isEmpty then
          return s
        else
          let s := addLine s
          match type? with
          | none      => return s
          | some type =>
            let typeFmt ← Meta.ppExpr type
            return (s ++ (Format.joinSep ids.reverse (format " ") ++ " :" ++ Format.nest indent (Format.line ++ typeFmt)).group).pretty
      let rec ppVars (varNames : List Name) (prevType? : Option Expr) (s : String) (localDecl : LocalDecl) : MetaM (List Name × Option Expr × String) := do
        match localDecl with
        | .cdecl _ _ varName type _ _ =>
          let varName := varName.simpMacroScopes
          let type ← instantiateMVars type
          if prevType? == none || prevType? == some type then
            return (varName :: varNames, some type, s)
          else do
            let s ← pushPending varNames prevType? s
            return ([varName], some type, s)
        | .ldecl _ _ varName type val _ _ => do
          let varName := varName.simpMacroScopes
          let s ← pushPending varNames prevType? s
          let s  := addLine s
          let type ← instantiateMVars type
          let typeFmt ← Meta.ppExpr type
          let mut fmtElem  := format varName ++ " : " ++ typeFmt
          let val ← instantiateMVars val
          let valFmt ← Meta.ppExpr val
          fmtElem := fmtElem ++ " :=" ++ Format.nest indent (Format.line ++ valFmt)
          let s := s ++ fmtElem.group.pretty
          return ([], none, s)
      let (varNames, type?, s) ← lctx.foldlM (init := ([], none, "")) fun (varNames, prevType?, s) (localDecl : LocalDecl) =>
         -- for structuredStateBefore/After we want to keep these by default
         if localDecl.isAuxDecl || localDecl.isImplementationDetail then
           -- Ignore auxiliary declarations and implementation details.
           return (varNames, prevType?, s)
         else
           ppVars varNames prevType? s localDecl
      let s ← pushPending varNames type? s
      let goalTypeFmt ← Meta.ppExpr (← instantiateMVars mvarDecl.type)
      let goalFmt := Meta.getGoalPrefix mvarDecl ++ Format.nest indent goalTypeFmt
      let s := s ++ "\n" ++ goalFmt.pretty
      match mvarDecl.userName with
      | Name.anonymous => return s
      | name           => return "case " ++ name.eraseMacroScopes.toString ++ "\n" ++ s


def ppGoals (ctx : ContextInfo) (goals : List MVarId) : IO String :=
  if goals.isEmpty then
    return "no goals"
  else
    let fmt := ctx.runMetaM {} (return Std.Format.prefixJoin "\n\n" (← goals.mapM (ppGoal ·)))
    return (← fmt).pretty.trimAscii.toString


end Pp


-- Structured extraction of the proof state into a JSON file
namespace StructuredState

private def addLine (s : String) : String :=
  if s.isEmpty then s else s ++ "\n"

private def binderInfoToString : BinderInfo → String
  -- Binder types
  | .default        => "default"
  | .implicit       => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit   => "instImplicit"

private def localDeclKindToString : LocalDeclKind → String
  -- kinds of localDecl, see: https://lean-lang.org/doc/api/Lean/LocalContext.html#Lean.LocalDeclKind
  | .default    => "default"
  | .implDetail => "implDetail"  -- e.g. only locally defined functions of form ``fun f``
  | .auxDecl    => "auxDecl"  -- mainly used for recursive functions, stand in for the function name that is defined

private def exprTypeToString : Expr → String
  -- Expr types _ stands in for possible arguments they require e.g. bvar is type Nat → Expr so we spoof the Nat
  | .bvar _           => "bvar"
  | .fvar _           => "fvar"
  | .mvar _           => "mvar"
  | .sort _           => "sort"
  | .const _ _        => "const"
  | .app _ _          => "app"
  | .lam _ _ _ _      => "lam"
  | .forallE _ _ _ _  => "forallE"
  | .letE _ _ _ _ _   => "letE"
  | .lit _            => "lit"
  | .mdata _ _        => "mdata"
  | .proj _ _ _       => "proj"

private def jsonKind (kind : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("kind", Json.str kind) :: fields)

partial def exprToJson : Expr → Json
  | .bvar i =>
      jsonKind "bvar" [("index", toJson i)]
  | .fvar id =>
      jsonKind "fvar" [("fvarId", Json.str id.name.toString)]
  | .mvar id =>
      jsonKind "mvar" [("mvarId", Json.str id.name.toString)]
  | .sort u =>
      jsonKind "sort" [("level", Json.str (toString u))]
  | .const name levels =>
      jsonKind "const" [
        ("name", Json.str name.toString),
        ("levels", toJson (levels.map fun u => toString u))
      ]
  | .app fn arg =>
      jsonKind "app" [("fn", exprToJson fn), ("arg", exprToJson arg)]
  | .lam name type body bi =>
      jsonKind "lam" [
        ("name", Json.str name.toString),
        ("type", exprToJson type),
        ("body", exprToJson body),
        ("bi", Json.str (binderInfoToString bi))
      ]
  | .forallE name type body bi =>
      jsonKind "forallE" [
        ("name", Json.str name.toString),
        ("type", exprToJson type),
        ("body", exprToJson body),
        ("bi", Json.str (binderInfoToString bi))
      ]
  | .letE name type value body nondep =>
      jsonKind "letE" [
        ("name", Json.str name.toString),
        ("type", exprToJson type),
        ("value", exprToJson value),
        ("body", exprToJson body),
        ("nondep", toJson nondep)
      ]
  | .lit (.natVal n) =>
      jsonKind "lit" [("literalKind", Json.str "natVal"), ("value", toJson n)]
  | .lit (.strVal s) =>
      jsonKind "lit" [("literalKind", Json.str "strVal"), ("value", Json.str s)]
  | .mdata _ e =>
      jsonKind "mdata" [("expr", exprToJson e)]
  | .proj typeName idx struct =>
      jsonKind "proj" [
        ("typeName", Json.str typeName.toString),
        ("idx", toJson idx),
        ("struct", exprToJson struct)
      ]

private def buildExprTrace (expr : Expr) : MetaM ExprTrace := do
  let expr ← instantiateMVars expr
  let exprFmt ← Meta.ppExpr expr  -- The actual Lean ``Expr``
  let exprTrace : ExprTrace := {
    kind := exprTypeToString expr
    pretty := exprFmt.pretty
    data := exprToJson expr
  }
  return exprTrace

  /--
  A local declaration is any information like x := 3 or x : Nat, i.e. info in the local context of a goal
  localDecl is differentiated into constants and let's, see: https://lean-lang.org/doc/api/Lean/LocalContext.html#Lean.LocalDecl
  constant local declaration
    matches cdecl typ which always has index, fvarId, userName, type, bi, and kind

    index: local context index (enumeration)
    fvarId: free variable ID for matching number to definition, this is done with lctx's fvarIdToDecl
    userName: user facing name
    type: Lean Expr
    bi: binder info like type, see above
    kind: kind of localDecl, see above

  let local declaration
    does not have binder info as it is a let binding
    additionally has the following info:

    value: value of the let expr, e.g. 3
    nondep: some ldecls are treated like cdecls internally based on this flag, not sure exactly how important

  -/
private def buildLocalDeclarationTrace (localDecl : LocalDecl) : MetaM LocalDeclarationTrace := do  -- we need MetaM for pretty print
  match localDecl with
  | .cdecl index fvarId userName type bi kind => do
    let type ← instantiateMVars type
    let cdcl : LocalDeclarationTrace := {

      index := index,
      declType := "cdecl",
      fvarId := fvarId.name.toString,
      userName := userName.toString,
      type := exprToJson type,
      kind := localDeclKindToString kind,
      bi := some (binderInfoToString bi),
      value := none,
      nondep := none
    }
    return cdcl
  -- let declaration e.g. x : Nat x = 3
  | .ldecl index fvarId userName type value nondep kind => do
    let type ← instantiateMVars type
    let value ← instantiateMVars value
    let ldcl : LocalDeclarationTrace := {
      index := index,
      declType := "ldecl",
      fvarId := fvarId.name.toString,
      userName := userName.toString,
      type := exprToJson type,
      kind := localDeclKindToString kind,
      bi := none,
      value := some (exprToJson value),
      nondep := some nondep,
    }
    return ldcl

private def buildLocalContext (lctx : LocalContext) : MetaM (Array LocalDeclarationTrace) :=  -- we need MetaM for pretty print
  lctx.foldlM (init := #[]) fun s localDecl =>  -- start with localDecl from first
    return s.push (← buildLocalDeclarationTrace localDecl)  -- accumulate in an array s

private def buildGoal (mvarId : MVarId) : MetaM (Option GoalTrace) := do
  match (← getMCtx).findDecl? mvarId with
  | none          => return none
  | some mvarDecl =>
    let lctx           := mvarDecl.lctx

    -- considers the current goals local context as the entire context there is (prevents alien context)
    Meta.withLCtx lctx mvarDecl.localInstances do
      let lctx ← buildLocalContext lctx
      let target ← buildExprTrace mvarDecl.type
      let goalTrace : GoalTrace := {
        index := mvarId,
        lctx := lctx,
        target := target
      }
      return some goalTrace


def buildGoals (ctx : ContextInfo) (goals : List MVarId) : IO (Array GoalTrace) := do
  if goals.isEmpty then
    Logging.logDebug "goals empty, returning empty JSON"
    return #[]
  else
    Logging.logDebug "Goals found, creating "
    let goals ← ctx.runMetaM {} (goals.mapM buildGoal)
    return goals.filterMap id |>.toArray


end StructuredState


namespace Path

/--
Return the path of `path` relative to `parent`.
-/
def relativeTo (path parent : FilePath) : Option FilePath :=
  let rec componentsRelativeTo (pathComps parentComps : List String) : Option FilePath :=
    match pathComps, parentComps with
    | _, [] => mkFilePath pathComps
    | [], _ => none
    | (h₁ :: t₁), (h₂ :: t₂) =>
      if h₁ == h₂ then
        componentsRelativeTo t₁ t₂
      else
        none

    componentsRelativeTo path.components parent.components


/--
Return if the path `path` is relative to `parent`.
-/
def isRelativeTo (path parent : FilePath) : Bool :=
  match relativeTo path parent with
  | some _ => true
  | none => false


/--
Convert the path `path` to an absolute path.
-/
def toAbsolute (path : FilePath) : IO FilePath := do
  if path.isAbsolute then
    pure path
  else
    let cwd ← IO.currentDir
    pure $ cwd / path


private def trim (path : FilePath) : FilePath :=
  assert! path.isRelative
  mkFilePath $ path.components.filter (· != ".")


def packagesDir : FilePath :=
  if Lake.defaultPackagesDir == "packages"  then
    ".lake" / Lake.defaultPackagesDir
  else
    Lake.defaultPackagesDir


def buildDir : FilePath :=
  if Lake.defaultPackagesDir.fileName == "packages" then  -- Lean >= v4.3.0-rc2
    ".lake/build"
  else  -- Lean < v4.3.0-rc2
   "build"


def libDir : FilePath := buildDir / "lib" / "lean"


/--
Convert the path of a *.lean file to its corresponding file (e.g., *.olean) in the "build" directory.
-/
def toBuildDir (subDir : FilePath) (path : FilePath) (ext : String) : Option FilePath :=
  let path' := (trim path).withExtension ext
  match relativeTo path' $ packagesDir / "lean4/src" with
  | some p =>
    match relativeTo p "lean/lake" with
    | some p' => packagesDir / "lean4/lib/lean" / p'
    | none => packagesDir / "lean4/lib" / p
  | none => match relativeTo path' packagesDir with
    | some p =>
      match p.components with
      | [] => none
      | hd :: tl => packagesDir / hd / buildDir / subDir / (mkFilePath tl)
    | none => buildDir / subDir / path'


/--
The reverse of `toBuildDir`.
-/
-- proofwidgets/build/lib/ProofWidgets/Compat.lean
-- proofwidgets/.lake/build/lib
def toSrcDir! (path : FilePath) (ext : String) : FilePath :=
  let path' := (trim path).withExtension ext
  match relativeTo path' $ packagesDir / "lean4/lib" with
  | some p =>  -- E.g., `.lake/packages/lean4/lib/lean/Init/Prelude.olean` -> `.lake/packages/lean4/src/lean/Init/Prelude.lean`
    packagesDir / "lean4/src" / p
  | none =>
    match relativeTo path' packagesDir with
    | some p =>  -- E.g., `.lake/packages/aesop/.lake/build/lib/lean/Aesop.olean`-> `.lake/packages/aesop/Aesop.lean`
      let pkgName := p.components.head!
      let sep := "build/lib/lean/"
      packagesDir / pkgName / (p.toString.splitOn sep |>.tail!.head!)
    | none =>
      -- E.g., `.lake/build/lib/lean/Mathlib/LinearAlgebra/Basic.olean` -> `Mathlib/LinearAlgebra/Basic.lean`
      relativeTo path' libDir |>.get!


/--
Create all parent directories of `p` if they don't exist.
-/
def makeParentDirs (p : FilePath) : IO Unit := do
  let some parent := p.parent | throw $ IO.userError s!"Unable to get the parent of {p}"
  IO.FS.createDirAll parent


/--
Return the *.lean file corresponding to a module name.
-/
def findLean (mod : Name) : IO FilePath := do
  let modStr := mod.toString
  if modStr.startsWith "«lake-packages»." then
    return FilePath.mk (modStr.replace "«lake-packages»" "lake-packages" |>.replace "." "/") |>.withExtension "lean"
  if modStr.startsWith "«.lake»." then
    return FilePath.mk (modStr.replace "«.lake»" ".lake" |>.replace "." "/") |>.withExtension "lean"
  if modStr == "Lake" then
    return packagesDir / "lean4/src/lean/lake/Lake.lean"
  let olean ← findOLean mod
  -- Remove a "build/lib/lean/" substring from the path.
  let lean := olean.toString.replace ".lake/build/lib/lean/" ""
    |>.replace "build/lib/lean/" "" |>.replace "lib/lean/Lake/" "lib/lean/lake/Lake/"
  let mut path := FilePath.mk lean |>.withExtension "lean"
  let leanLib ← getLibDir (← getBuildDir)
  if let some p := relativeTo path leanLib then
    path := packagesDir / "lean4/src/lean" / p

  let cwd ← IO.currentDir
  if path.isAbsolute then
    match relativeTo path cwd with
    | some relativePath => path := relativePath
    | none => pure ()

  assert! ← path.pathExists
  return path

end Path


namespace Traversal


private def appendMissingGoals (goals newGoals : List MVarId) : List MVarId :=
  -- appends the newGoals to goals which are not already in it, basically list(union(goals, newGoals))
  -- appending prevents the focused goal from changing
  newGoals.foldl (init := goals) fun goals goal =>
    if goals.contains goal then goals else goals ++ [goal]


/--
Reconstruct goals hidden by an enclosing focus operation, e.g. a bullet: •

The tactic's locally visible goals remain first. Goals saved by the nearest
ancestor (i.e.an outer scope of a focused goal) are appended before goals saved by outer ancestors.
Goals removed by the tactic, assigned goals, and goals unavailable in the endpoint metavariable
context are omitted.
-/
private def reconstructFullScopeGoals
    (ctx : ContextInfo) (goals localGoalsBefore : List MVarId)
    (ancestors : List TacticInfo) : IO (List MVarId) := do

  -- In ancestor order going outward in scope append their goals
  -- e.g. if we have two bullets it would go outward to: bullet -> outer state -> further out state
  let candidates := ancestors.foldl (init := goals) fun goals ancestor =>
    appendMissingGoals goals ancestor.goalsBefore

  -- keep those goals that either exist after the tactic or were newly appended (come from outer scope)
  -- those that were solved by the tactic are filtered out
  let candidates := candidates.filter fun goal =>
    goals.contains goal || !localGoalsBefore.contains goal

  -- Keep the candidate only if Lean currently knows it and it is still an unfilled metavariable.
  -- Removes p ∧ q goal after e.g. And.intro splits the goal into subgoals
  ctx.runMetaM {} do
    let mctx ← getMCtx
    candidates.filterM fun goal =>
      match mctx.findDecl? goal with
      | none => pure false
      | some _ => not <$> goal.isAssigned


/--
Extract tactic information from `TacticInfo` in `InfoTree`.
-/
private def visitTacticInfo (ctx : ContextInfo) (ti : TacticInfo) (parent : InfoTree)
    (ancestors : List TacticInfo) : TraceM Unit := do
  match ti.stx.getKind with
  | ``Lean.Parser.Term.byTactic =>
    match ti.stx with
    | .node _ _ #[.atom _ "by", .node _ ``Lean.Parser.Tactic.tacticSeq _] => pure ()
    | _ => assert! false

  | ``Lean.Parser.Tactic.tacticSeq =>
    match ti.stx with
    | .node _ _ #[.node _ ``Lean.Parser.Tactic.tacticSeq1Indented _] => pure ()
    | .node _ _ #[.node _ ``Lean.Parser.Tactic.tacticSeqBracketed _] => pure ()
    | _ => assert! false

  | _ => pure ()

  match parent with
  | .node (Info.ofTacticInfo i) _ =>
    match i.stx.getKind with
    | ``Lean.Parser.Tactic.tacticSeq1Indented | ``Lean.Parser.Tactic.tacticSeqBracketed | ``Lean.Parser.Tactic.rewriteSeq =>
      let ctxBefore := { ctx with mctx := ti.mctxBefore }
      let ctxAfter := { ctx with mctx := ti.mctxAfter }
      let fullScopeGoalsBefore ← reconstructFullScopeGoals ctxBefore ti.goalsBefore ti.goalsBefore ancestors
      let fullScopeGoalsAfter ← reconstructFullScopeGoals ctxAfter ti.goalsAfter ti.goalsBefore ancestors
      let stateBefore ← Pp.ppGoals ctxBefore ti.goalsBefore
      let stateAfter ← Pp.ppGoals ctxAfter ti.goalsAfter

      -- we should add the structured state extraction here
      let structuredStateBefore ← StructuredState.buildGoals ctxBefore fullScopeGoalsBefore
      let structuredStateAfter ← StructuredState.buildGoals ctxAfter fullScopeGoalsAfter

      -- Pretty states only show the locally focused goals. Filter no-ops using
      -- the complete structured frontier so hidden sibling changes are kept.
      if stateBefore == "no goals" ||
          toJson structuredStateBefore == toJson structuredStateAfter then
        pure ()
      else
        let some posBefore := ti.stx.getPos? true | pure ()
        let some posAfter := ti.stx.getTailPos? true | pure ()
        match ti.stx with
        | .node _ _ _ =>
          modify fun trace => {
            trace with tactics := trace.tactics.push {
              stateBefore := stateBefore,
              stateAfter := stateAfter,
              -- Added structuredState JSON
              structuredStateBefore := structuredStateBefore,
              structuredStateAfter := structuredStateAfter,
              pos := posBefore,
              endPos := posAfter,
             }
          }
        | _ => pure ()
    | _ => pure ()
  | _ => pure ()


/--
Extract premise information from `TermInfo` in `InfoTree`.
-/
private def visitTermInfo (ti : TermInfo) (env : Environment) : TraceM Unit := do
  let some fullName := ti.expr.constName? | return ()
  let fileMap ← getFileMap

  let posBefore := match ti.toElabInfo.stx.getPos? with
    | some posInfo => fileMap.toPosition posInfo
    | none => none

  let posAfter := match ti.toElabInfo.stx.getTailPos? with
    | some posInfo => fileMap.toPosition posInfo
    | none => none

  let decRanges ← withEnv env $ findDeclarationRanges? fullName
  let defPos := decRanges >>= fun (decR : DeclarationRanges) => decR.selectionRange.pos
  let defEndPos := decRanges >>= fun (decR : DeclarationRanges) => decR.selectionRange.endPos

  let modName :=
  if let some modIdx := env.const2ModIdx.get? fullName then
    env.header.moduleNames[modIdx.toNat]!
  else
    env.header.mainModule

  let mut defPath := toString $ ← Path.findLean modName
  while defPath.startsWith "./" do
    defPath := defPath.drop 2 |>.toString
  if defPath.startsWith "/lake/" then
    defPath := ".lake/" ++ (defPath.drop 6)

  if defPos != posBefore ∧ defEndPos != posAfter then  -- Don't include defintions as premises.
    modify fun trace => {
        trace with premises := trace.premises.push {
          fullName := toString fullName,
          defPos := defPos,
          defEndPos := defEndPos,
          defPath := defPath,
          modName := toString modName,
          pos := posBefore,
          endPos := posAfter,
        }
    }


private def visitInfo (ctx : ContextInfo) (i : Info) (parent : InfoTree) (env : Environment)
    (ancestors : List TacticInfo) : TraceM Unit := do
  match i with
  | .ofTacticInfo ti => visitTacticInfo ctx ti parent ancestors
  | .ofTermInfo ti => visitTermInfo ti env
  | _ => pure ()


private partial def traverseTree (ctx: ContextInfo) (tree : InfoTree)
(parent : InfoTree) (env : Environment) (ancestors : List TacticInfo := []) : TraceM Unit := do
  match tree with
  | .context ctx' t =>
    match ctx'.mergeIntoOuter? ctx with
    | some ctx' => traverseTree ctx' t tree env ancestors
    | none => panic! "fail to synthesis contextInfo when traversing infoTree"
  | .node i children =>
    visitInfo ctx i parent env ancestors
    -- If the child node contains tactic info it receives the ancestral (outer scope) info as well
    let childAncestors := match i with
      | .ofTacticInfo ti =>
        if ti.stx.getKind == ``Lean.Parser.Term.byTactic then [ti]
        else ti :: ancestors
      | _ => ancestors
    for x in children do
      traverseTree ctx x tree env childAncestors
  | _ => pure ()


private def traverseTopLevelTree (tree : InfoTree) (env : Environment) : TraceM Unit := do
  match tree with
  | .context ctx t =>
    match ctx.mergeIntoOuter? none with
    | some ctx => traverseTree ctx t tree env
    | none => panic! "fail to synthesis contextInfo for top-level infoTree"
  | _ => pure ()


/--
Process an array of `InfoTree` (one for each top-level command in the file).
-/
def traverseForest (trees : Array InfoTree) (env : Environment) : TraceM Trace := do
  for t in trees do
    traverseTopLevelTree t env
  get


end Traversal


open Traversal

/--
Trace a *.lean file.
-/
unsafe def processFile (path : FilePath) : IO Unit := do
  println! path
  let input ← IO.FS.readFile path
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx

  if messages.hasErrors then
    for msg in messages.toList do
      if msg.severity == .error then
        println! "ERROR: {← msg.toString}"
    throw $ IO.userError "Errors during import; aborting"

  let env := env.setMainModule (← moduleNameOfFileName path none)
  let commandState := { Command.mkState env messages {} with infoState.enabled := true }
  let s ← IO.processCommands inputCtx parserState commandState
  let env' := s.commandState.env
  let commands := s.commands.pop -- Remove EOI command.
  let trees := s.commandState.infoState.trees.toArray

  let traceM := (traverseForest trees env').run' ⟨#[header] ++ commands, #[], #[]⟩
  let (trace, _) ← traceM.run'.toIO {fileName := s!"{path}", fileMap := FileMap.ofString input} {env := env}

  let cwd ← IO.currentDir
  assert! cwd.fileName != "lean4"

  let some relativePath := Path.relativeTo path cwd | throw $ IO.userError s!"Invalid path: {path}"
  let json_path := Path.toBuildDir "ir" relativePath "ast.json" |>.get!
  Path.makeParentDirs json_path
  IO.FS.writeFile json_path (toJson trace).pretty

  let dep_path := Path.toBuildDir "ir" relativePath "dep_paths" |>.get!
  Path.makeParentDirs dep_path
  let mut s := ""

  for dep in headerToImports header do
    let leanPath ← Path.findLean dep.module
    s := s ++ "\n" ++ leanPath.toString
  IO.FS.writeFile dep_path s.trimAscii.toString


end LeanDojo


open LeanDojo

/--
Whether a *.lean file should be traced.
-/
def shouldProcess (path : FilePath) (noDeps : Bool) : IO Bool := do
  if (← path.isDir) ∨ path.extension != "lean" then
    return false

  let cwd ← IO.currentDir
  let some relativePath := Path.relativeTo path cwd |
    throw $ IO.userError s!"Invalid path: {path}"

  if noDeps ∧ Path.isRelativeTo relativePath Path.packagesDir then
    return false

  let some oleanPath := Path.toBuildDir "lib/lean" relativePath "olean" |
    throw $ IO.userError s!"Invalid path: {path}"
  return ← oleanPath.pathExists


/--
Trace all *.lean files in the current directory whose corresponding *.olean file exists.
-/
def processAllFiles (noDeps : Bool) : IO Unit := do
    let cwd ← IO.currentDir
    assert! cwd.fileName != "lean4"

    let mut tasks := #[]
    for path in ← System.FilePath.walkDir cwd do
      if ← shouldProcess path noDeps then
        let t ← IO.asTask $ IO.Process.run
          {cmd := "lake", args := #["env", "lean", "--run", "ExtractData.lean", path.toString]}
        tasks := tasks.push (t, path)

    for (t, path) in tasks do
      match ← IO.wait t with
      | Except.error _ =>
        println! s!"WARNING: Failed to process {path}"
        pure ()
        -- throw e
      | Except.ok _ => pure ()


unsafe def main (args : List String) : IO Unit := do
  match args with
  | ["noDeps"] => processAllFiles (noDeps := true)
  | [path] => processFile (← Path.toAbsolute ⟨path⟩)
  | [] => processAllFiles (noDeps := false)
  | _ => throw $ IO.userError "Invalid arguments"
