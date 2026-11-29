# Proof of Type $B$ Parking Conjecture 1.1 ($B_{n+1}$-Extension of $R[(\mathbb{Z}/m\mathbb{Z})^n]$ and Wreath-Product Lift)

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving Conjecture 1.1 of Anthony Adams, Joshua Dorsam, Lily Levitsky, and Megan Mann (*On Extending Type B Parking Spaces*, [arXiv:2601.18090](https://arxiv.org/abs/2601.18090)): for all $n \ge 0$ and $m \ge 1$, the $B_n$-representation $R[(\mathbb{Z}/m\mathbb{Z})^n]$ extends along the standard inclusion $B_n \hookrightarrow B_{n+1}$ to a representation of $B_{n+1}$ on the sum-zero hyperplane module $R[X_{n+1}(m)]$ over any commutative ring $R$ in which $2$ is invertible (specializing to $\mathbb{C}$ and to the Armstrong–Reiner–Rhoades type $B$ parking space at $m = 2n + 1$), together with the general wreath-product extension for diagonal tensor-power representations of $G \wr S_n \hookrightarrow G \wr S_{n+1}$ (`TypeBParking.wreath_tensor_power_extends`). Internally in `Solution` modules, the extension is witnessed by an explicit monomial action; the compared `Challenge.lean` theorems state existential extension and equivariant isomorphism.

*Priority and ancillary checks:* Novelty is stated relative to Conjecture 1.1 in Adams–Dorsam–Levitsky–Mann ([arXiv:2601.18090](https://arxiv.org/abs/2601.18090)) and the cited references; broader priority across the wider literature is left open. Elementary anti-vacuity checks (`signedPerm_card`, `embedSignedPerm_injective`) are retained as ancillary checks in `Solution` modules rather than selected theorems in `comparator.json`.

## Exported Theorems (`Challenge.lean`)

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

- A. Adams, J. Dorsam, L. Levitsky, and M. Mann, *On Extending Type B Parking Spaces*, [arXiv:2601.18090](https://arxiv.org/abs/2601.18090) (2026), Definition 2.12 and Conjecture 1.1.
- D. Armstrong, V. Reiner, and B. Rhoades, *Parking spaces*, Adv. Math. **269** (2015), 647–706, [arXiv:1204.1760](https://arxiv.org/abs/1204.1760).
- A. Berget and B. Rhoades, *Extending the parking space*, J. Combin. Theory Ser. A **123** (2014), 43–56, [arXiv:1303.5505](https://arxiv.org/abs/1303.5505).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
