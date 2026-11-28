# Proof of Type $B$ Parking Conjecture 1.1 ($B_{n+1}$-Extension of the $m$-Parking Space)

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving Conjecture 1.1 of [arXiv:2601.18090](https://arxiv.org/abs/2601.18090): the $B_n$-representation on the Type $B$ $m$-parking space extends to an explicit representation of $B_{n+1}$ (via an explicit involution on $R[\mathbb{Z}/m\mathbb{Z}]$ over any commutative ring $R$ in which $2$ is invertible, specializing to $\mathbb{C}$ and $\mathbb{Q}$). Scope note: proves Conjecture 1.1 specifically; the wreath-product lift is not formalized here.

## Exported Theorems (`Challenge.lean`)

- `TypeBParking.signedPerm_card`
- `TypeBParking.embedSignedPerm_injective`
- `TypeBParking.wreath_tensor_power_extends`
- `TypeBParking.conjecture_1_1_ring`
- `TypeBParking.conjecture_1_1_complex`
- `TypeBParking.typeB_parking_space_extends`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.
## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- Type B parking spaces and $B_{n+1}$-extensions, [arXiv:2601.18090](https://arxiv.org/abs/2601.18090) (2026), Definition 2.12 and Conjecture 1.1.

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
