# Two infinite families of covering bounds in Lean 4

Lean 4 proofs for every positive integer $s$ of

* $C(45s,25s,4)\ge22$ via four-set counting
* $C_6(45s,25s,2)\ge22$ via an integral determinant

The subscript six requires at least six block indices for each distinct pair. Blocks are finite sets and the index map may repeat values.

These are lower bounds. Whether 22 blocks suffice remains a separate question.

James S. directed the research. ChatGPT, Neon and Codex assisted with mathematical development, formalization and review. No claim of priority or peer review is made.

## Review

Read [PROOF.md](PROOF.md) for both proofs, [MATHEMATICAL_AUDIT.md](MATHEMATICAL_AUDIT.md) for the adversarial checks, and [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md) for theorem signatures and the module inventory. [Audit.lean](Audit.lean) checks both results against statements written without the project definitions.

Use Bash, Git, Python 3.9 or newer, GNU sha256sum and elan with Lean 4.19.0. From the extracted directory run

```bash
sha256sum -c SHA256SUMS
lake exe cache get
bash verify.sh
```

The cache command is optional when the pinned dependencies and their compiled modules are already present. A first online setup needs access to Lean and the dependencies. For offline review, place a local copy of the matching Lake package checkouts with their compiled dependencies in `.lake/packages`. The checkouts must retain their Git metadata. The supplied archive contains no build cache. The toolchain file selects Lean 4.19.0 and the manifest locks mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and pins all transitive packages.

Verification removes the local project build directory, builds every project module, runs Lean on the independent examples and axiom queries, and checks the results against the allowlist. It also checks dependency revisions and the packaged checksums. The Python checker reads build evidence only. Lean carries out all mathematical verification. Run logs go to `.lake/review/`. The archived [evidence](evidence/) directory records the pre-packaging clean run.

The four-covering proof imports `Infinite.Lower`. Its proof does not depend on the determinant argument. Import `Infinite` to load all results. No external data files are required.
