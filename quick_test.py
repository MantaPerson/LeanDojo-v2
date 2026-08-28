from lean_dojo_v2.database import DynamicDatabase

database = DynamicDatabase()
database.trace_repository(
    url="https://github.com/MantaPerson/lean4-example",
    commit="c63598c0b666858e51a8ffb4753e822d596495d3",
    build_deps=False,
)
