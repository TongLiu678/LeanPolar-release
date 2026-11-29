# LeanPolar

**v0.1.0**

Developed by **Tong Liu**.

LeanPolar is a Lean 4 library for classical polarization optics. It formalizes
Jones amplitudes, Stokes vectors, and coherency matrices. It also provides
exact certificates for selected polarization and covariance uncertainty sets.

## Run the Stokes example

From the package root, use `elan` to select the pinned Lean 4.31.0 toolchain.
Lake resolves the dependency revisions in `lake-manifest.json`. First-time
dependency and build setup can require several GiB.

```sh
lake build +LeanPolar.Stokes.Cone
lake env lean examples/StokesPSD.lean
```

The example checks that the Stokes vector `(1, 0, 0, 1)` satisfies the physical
Stokes cone inequalities and uses the library's equivalence to prove that its
coherency matrix is positive semidefinite. Lean exits successfully and prints
the type of `LeanPolar.Demo.rightCircularCoherencyPSD`.
Both commands passed with Lean 4.31.0 and the pinned dependencies already
available in the build environment.

This library orders the coordinates as `(S₀, S₁, S₂, S₃)` and uses
`(S₂ − iS₃)/2` for the upper-right coherency entry. The example's
`rightCircular` state has `S₃ = +1` under that convention. Relating this name
to laboratory handedness requires a propagation, viewing, and time convention.

## Verify the package

The library sources are from the frozen commit
`1b49aecddaab2f04bf6a8ab0f1c79a60764cab15`. The recorded full replay built
259 formal modules and found zero unexpected axioms. The
[baseline audit](evidence/source-build-audit.json) records its scope and
compiler trust dependencies. The Stokes example is a separate consumer of
the frozen library. The [source map](THEOREM_MAP.md) lists further examples.

Check the packaged files and frozen source closure with Python 3.10 or later.

```sh
python3 -B scripts/current_replay.py verify --root .
```

For a full replay from a fresh extraction, use Bash 4+, Git, Python 3.10+,
and a new output directory. The command below fetches the pinned dependencies
and writes the replay receipt to `../leanpolar-replay/receipt.json`. An
existing cache at the exact pinned revisions can be used by omitting
`FETCH_PINNED_DEPENDENCIES=1`.

```sh
FETCH_PINNED_DEPENDENCIES=1 bash scripts/reproduce_current.sh ../leanpolar-replay
```

## License

LeanPolar's original source code and examples are licensed under the
Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE.md](NOTICE.md).
