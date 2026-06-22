from lean_dojo_v2.database import DynamicDatabase

database = DynamicDatabase()
database.trace_repository(
    url="https://github.com/MantaPerson/lean4-example",
    commit="3d47e981d71dcc406243c262b97988b6db6504fb",
    build_deps=False,
)
