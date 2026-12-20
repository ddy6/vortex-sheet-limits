# Straight vortex-sheet limits in Lean 4

Which straight vortex sheets can arise as weak-* limits of relative equilibria of the two-dimensional Euler equations?

The [classification theorem](VortexSheets/Classification.lean) gives an exact answer for nonzero atomless signed data on a line. In a Euclidean coordinate along the line, the attainable densities are precisely the signed semicircle profiles

$$
\lambda(x) = 2\omega\sqrt{\max\{R^2-(x-c)^2,0\}},
\qquad R>0,\quad \omega\ne 0.
$$

Each approximating vorticity is bounded and compactly supported and satisfies the [unforced transport equation](VortexSheets/TransportBase.lean) in its own rigid frame. [Weak-* convergence](VortexSheets/Rows.lean) means convergence against every continuous function vanishing at infinity on the plane.

## Verify the proofs

Install [elan](https://lean-lang.org/install/manual/) and Git. The project pins Lean and mathlib to version 4.24.0. Run the following commands in a shell with Lake on the path.

~~~sh
git clone https://github.com/ddy6/vortex-sheet-limits.git
cd vortex-sheet-limits
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' VortexSheets/*.lean | sort -u)
lake build
lake env lean Check.lean
lake env lean --run ReplayProject.lean
~~~

The build checks the proofs. [Check.lean](Check.lean) reports the axioms used by 51 selected declarations. Each should list only `propext`, `Classical.choice` and `Quot.sound`.

[ReplayProject.lean](ReplayProject.lean) sends every compiled declaration in the `VortexSheets` library through the pinned Lean kernel again. It starts from the external dependencies and checks the axioms used across the whole library. A successful run ends with `All kernel replays finished.`

The [verification guide](FORMALIZATION.md) explains the hypotheses, shows how to print the theorem statements and describes the scope of each check.

## Where to start

| Question | Lean source |
| --- | --- |
| Which limits occur, and what happens to the rigid frames? | [Classification](VortexSheets/Classification.lean) |
| How do thin Kirchhoff ellipses realize the profiles? | [Realization](VortexSheets/Realization.lean) |
| Why is the nonzero Prandtl–Munk sheet excluded? | [Exclusion](VortexSheets/Exclusion.lean) and [signed patches](VortexSheets/Patches.lean) |
| How does the proof handle concentration near the diagonal? | [Approximation](VortexSheets/Approximation.lean) and [passage to the limit](VortexSheets/WeakLimit.lean) |

## License

The Lean formalization, verification scripts and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE).
