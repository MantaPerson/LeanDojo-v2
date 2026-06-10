from lean_dojo_v2.database import DynamicDatabase

database = DynamicDatabase()
database.trace_repository(
    url="https://github.com/MantaPerson/lean4-example",
    commit="00a37363ebf475626b54594d44ebb90c194812aa",
    build_deps=False,
)
