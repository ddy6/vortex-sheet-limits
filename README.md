# Straight vortex sheets as weak-* limits of Euler relative equilibria

## Theorem 2. Straight limits

Let $w_n$ be bounded, compactly supported Borel vorticities in the plane, each an [unforced Euler relative equilibrium](VortexSheets/TransportBase.lean) in a prescribed rigid frame. Suppose that the signed measures $w_n\thinspace\mathrm{d}A$ converge weak-* against continuous functions vanishing at infinity to a nonzero atomless finite signed measure $\mu$ supported on a line.

Choose positively oriented orthonormal coordinates in which this line is the $x$-axis and write the prescribed frame fields as

~~~math
V_n(p)=(a_n,b_n)+\Omega_n Jp,\qquad J(x,y)=(-y,x).
~~~

There is a unique triple $(c,R,\Omega)$ with $c\in\mathbb R$, positive radius $R$ and $\Omega\ne0$ such that

~~~math
\mathrm{d}\mu(x,y)=2\Omega\sqrt{\max\{R^2-(x-c)^2,0\}}\,\mathrm{d}x\,\delta_0(\mathrm{d}y).
~~~

In these coordinates the full sequence of prescribed frames satisfies

~~~math
(a_n,b_n,\Omega_n)\longrightarrow (0,-\Omega c,\Omega).
~~~

Thus the fields $V_n$ converge uniformly on compact sets to rotation about $(c,0)$. Conversely, every such measure is a weak-* limit of constant-strength elliptical patches, with the strength varying along the sequence.

**[Assembled proof of Theorem 2](VortexSheets/StraightLimits.lean#L34)** · [Converse for every profile](VortexSheets/StraightLimits.lean#L86) · [Definitions and proof guide](FORMALIZATION.md#the-classification-theorem)

Both signs of vorticity may occur at each index. We assume no common bound on the supports, vorticity amplitudes, kinetic energies or frame coefficients. The limiting sheet necessarily has one sign. The convergence of the prescribed frames makes no assertion about convergence of the induced velocities.

### The Prandtl–Munk sheet

The translating sheet with strength $\alpha x/\sqrt{1-x^2}$ on $(-1,1)$, for $\alpha\ne0$, changes sign. It is therefore excluded, including for [finite sums of signed patches](VortexSheets/Patches.lean) in a common frame at each index. The [direct four-test proof](VortexSheets/Exclusion.lean) also gives a necessary condition for convergence on smooth compactly supported tests alone. The total absolute vorticity must tend to infinity. Existence under that weaker convergence remains open here.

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

The build checks the proofs. [Check.lean](Check.lean) reports the axioms used by 62 selected declarations. Each should list only `propext`, `Classical.choice` and `Quot.sound`.

[ReplayProject.lean](ReplayProject.lean) sends every compiled declaration in the `VortexSheets` library through the pinned Lean kernel again. It starts from the external dependencies, checks that the principal theorems are present before and after each replay, and checks the axioms used across the whole library. A successful run ends with `All kernel replays finished.`

The [verification guide](FORMALIZATION.md) explains the hypotheses, shows how to print the theorem statements and describes the scope of each check.

## Where to start

| Question | Lean source |
| --- | --- |
| How are signed measures on the line represented? | [Jordan parts](VortexSheets/SignedLine.lean) and [classification](VortexSheets/Classification.lean) |
| Why do the prescribed frame fields converge locally uniformly? | [Frame fields](VortexSheets/FrameFields.lean) |
| How do thin Kirchhoff ellipses realize the profiles? | [Realization](VortexSheets/Realization.lean) |
| Why is the nonzero Prandtl–Munk sheet excluded? | [Exclusion](VortexSheets/Exclusion.lean) and [signed patches](VortexSheets/Patches.lean) |
| How does the proof handle concentration near the diagonal? | [Simultaneous approximation](VortexSheets/JointApproximation.lean#L19) and [passage to the limit](VortexSheets/WeakLimit.lean) |

## License

The Lean formalization, verification scripts and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE).
