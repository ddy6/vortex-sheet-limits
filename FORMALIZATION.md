# Lean verification of straight vortex-sheet limits

[Classification.lean](VortexSheets/Classification.lean) characterizes all attainable nonzero atomless signed data on a straight line. The [classification section](#the-classification-theorem) explains the statement and the construction of every attainable profile.

[Exclusion.lean](VortexSheets/Exclusion.lean) proves `no_prandtl_munk_limit` and its patch specialization `no_prandtl_munk_patch_limit`. The latter explicitly tests convergence of planar area integrals to the singular density on the horizontal segment of length two. Amplitude, support, translation, and rotation may vary with the index. The target strength must be nonzero. [Patches.lean](VortexSheets/Patches.lean) gives the stronger explicit result `no_prandtl_munk_signed_patches` for finite sums of either sign, with one frame for the combined vorticity at each index.

The topology matters. For convergence to a nonzero Prandtl–Munk sheet against smooth compactly supported tests alone, `prandtl_munk_variation_tendsto_atTop` gives a necessary condition. Total absolute vorticity must tend to infinity. The theorem leaves existence under this weaker convergence undecided.

## Reproduce the check

Use [elan](https://lean-lang.org/install/manual/) and the pinned `lean-toolchain` and `lake-manifest.json`. The project uses Lean 4.24.0 and the matching mathlib release. With elan installed in its usual location, these commands run from the project root.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' VortexSheets/*.lean | sort -u)
lake build
lake env lean Check.lean
sed 's/#print axioms/#check/' Check.lean | lake env lean --stdin
```

The cache step downloads precompiled dependencies. The last two commands report the dependencies on axioms and the precise statements of the audited theorems. The audit covers 51 declarations. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## The four-test obstruction

For a test $\phi$, write the four entries of its row as

$$
R_\phi(\mu)=\left(\int\phi_x\,d\mu,\ \int\phi_y\,d\mu,\,
\int(x\phi_y-y\phi_x)\,d\mu,\ Q_\phi(\mu)\right).
$$

The fourth entry uses the [symmetrized interaction](VortexSheets/Kernel.lean) with $z^\perp=(-z_2,z_1)$,

$$
Q_\phi(\mu)=\frac{1}{4\pi}\iint_{p\ne q}
\frac{(\nabla\phi(p)-\nabla\phi(q))\cdot(p-q)^\perp}{|p-q|^2}
\,d\mu(p)\,d\mu(q).
$$

The kernel is zero on the diagonal. A table is **compatible** if its last column is a single real linear combination of the first three columns. In fluid terms all four equations must use the same rigid motion. Different tables may use different motions.

The four smooth compactly supported tests agree near $[-1,1]\times\{0\}$ with $x^2/2$, $y$, $xy$ and $x^3y$, in that order. For an atomless sheet supported on this segment with zero total circulation, write $M_j=\int x^j\,d\lambda$, $m=M_1$ and $\kappa=1/(4\pi)$. The table becomes

$$
\begin{pmatrix}
m & 0 & 0 & 0\\
0 & 0 & m & 0\\
0 & m & M_2 & 0\\
0 & M_3 & M_4 & \kappa m^2
\end{pmatrix}.
$$

Its determinant is $-\kappa m^5$. For the density $\alpha x/\sqrt{1-x^2}$ on $(-1,1)$ we have $m=\alpha\pi/2$. Every compatible table has determinant zero, as does every limit of such tables. The density table is therefore separated from the closure of the compatible tables whenever $\alpha\ne 0$. In the convention of [Protas, Llewellyn Smith and Sakajo](https://arxiv.org/abs/2101.09570v2), $\alpha=2$, the bottom right entry is $\pi/4$ and the determinant is $-\pi^4/4$.

| Lean file | What it proves |
| --- | --- |
| [Density](VortexSheets/Density.lean) | Integrability against continuous tests and the exact substitution $x=\cos\theta$ for the open-segment density. |
| [Moments](VortexSheets/Moments.lean) | Zero circulation and the exact first moment in angle coordinates. |
| [Axis](VortexSheets/Axis.lean) | Test expansions, kernel reduction off the diagonal, and the four rows for an abstract integral satisfying linearity and invariance under a change at one point. |
| [Frame](VortexSheets/Frame.lean) | The cofactor polynomial vanishes on the closure of compatible tables. This step requires no speed bound. |
| [Obstruction](VortexSheets/Obstruction.lean) | The actual angular integral satisfies those laws, including one-point invariance. It gives the general zero-mass obstruction and its angular specialization. |
| [PrandtlMunk](VortexSheets/PrandtlMunk.lean) | The main statement `prandtl_munk_density_separation` uses the singular density directly and assumes only $\alpha\ne0$. Its conclusion concerns the closure of tables in a finite-dimensional real space. |

## From Euler transport to the table

[TransportBase](VortexSheets/TransportBase.lean) defines `Equilibrium` for a measurable, pointwise bounded, compactly supported representative. The velocity is the whole-plane Biot–Savart integral. `Stationary` tests the velocity minus the supplied rigid field against the derivative of every smooth compactly supported scalar test, weighted by the vorticity. [Transport](VortexSheets/Transport.lean) derives the symmetrized formula by absolute integrability and oddness. [Rows](VortexSheets/Rows.lean) defines `WeakLimit` using every real continuous test vanishing at infinity. [Charge](VortexSheets/Charge.lean) represents a signed target by an integrable weight and a measurable map into the plane.

The kernel has different limits along different approaches to the diagonal. The proof in [Approximation](VortexSheets/Approximation.lean) modifies each test on sufficiently late approximants so that its row approaches the target row.

1. [Variation](VortexSheets/Variation.lean) derives a uniform absolute mass bound $M$ using the uniform boundedness principle. [VariationSmooth](VortexSheets/VariationSmooth.lean) proves the converse characterization by smooth tests with this bound.
2. [Heavy](VortexSheets/Heavy.lean) considers any ultrafilter refining the tails. At threshold $τ>0$, finitely many centers can carry more than $τ$ absolute mass in every neighborhood along the filter. Disjoint balls give the count. [Flatten](VortexSheets/Flatten.lean) modifies a test to be affine near those centers, keeping a fixed compact support bound and a fixed gradient Lipschitz constant $C$.
3. [Near](VortexSheets/Near.lean) proves that removing the near-diagonal part costs at most $MκCτ$ on the approximants. The modified gradient is either constant throughout a small ball or the ball has absolute mass at most $τ$. [Product](VortexSheets/Product.lean) passes the fixed continuous cutoff to the limit using finite uniform approximations of its slices. [RowLimit](VortexSheets/RowLimit.lean) uses dominated convergence on the fixed target.
4. [WeakLimit](VortexSheets/WeakLimit.lean) intersects finitely many tails. For every tolerance, each sufficiently late index admits a full table of modified tests with the required accuracy and the actual generator at that index. This proves closure without a bound on the generators. [PMTests](VortexSheets/PMTests.lean) and [PMCharge](VortexSheets/PMCharge.lean) identify the compact tests and the signed target used in `pm_planar_table`.

At full rank, [Recovery](VortexSheets/Recovery.lean) proves convergence of the supplied frames. For any convergent frames, `WeakLimit.solvesRow_of_tendsto` passes the scalar identity to the target and `WeakLimit.tendsto_interaction_of_tendsto` proves convergence of $Q$ for every unchanged test. Neither implication needs an atomless target. Frame convergence refers to the coefficients of the rigid fields. It does not assert convergence of the induced fluid velocities.

The plane in Lean uses the maximum norm for neighborhoods and estimates. The physical denominator is the squared Euclidean length. The factor $κ=1/(4π)$ includes the factor of one half from symmetrization.

## The classification theorem

[Classification](VortexSheets/Classification.lean) contains the three main conclusions. For `l : LineData X` and an oriented Euclidean coordinate system `T : Rigid`, the map `l.placed T` evaluates a test on the line $x\mapsto T(x,0)$. The definition of `Attainable` quantifies over sequences of equilibria and their actual generators. The definition of `Represents` compares integrals against all real $C_0$ functions of the line coordinate.

- `LineData.Nonzero.classification` proves attainability if and only if the data represent $2ω\sqrt{R^2-(x-c)^2}$ on the segment, with $R>0$ and $ω\ne0$. The real square root in Lean returns zero on negative inputs.
- `LineData.Nonzero.classify` also gives circulation $πωR^2$ and convergence of the actual velocity generators to rotation at speed $ω$ about $T(c,0)$. `LineData.Nonzero.generator_limit` uses uniqueness of the parameters when the profile is specified.
- `LineData.Represents.realize` uses the explicit Kirchhoff family. [EllipseVelocity](VortexSheets/EllipseVelocity.lean) computes the interior velocity by signed chord integration. [Kirchhoff](VortexSheets/Kirchhoff.lean) proves the unsymmetrized stationary equation. [Marginal](VortexSheets/Marginal.lean) evaluates slices and proves weak-* convergence.

[Line](VortexSheets/Line.lean) uses an integrable Borel real weight and a measurable real coordinate on an s-finite base, with each coordinate fiber null. A nonzero integral against some continuous compact test expresses nonvanishing. This covers ordinary atomless finite signed Radon measures by taking the identity coordinate on their total variation measure with the signed density as weight. That standard representation is the mathematical interpretation of the input. The exported statement takes parametrized data directly. [LineBasic](VortexSheets/LineBasic.lean) includes projection of an axis-supported diffuse charge. [ProfileMeasure](VortexSheets/ProfileMeasure.lean) extends equality to every Borel set.

[LineFrame](VortexSheets/LineFrame.lean) constructs an invertible minor. [Recovery](VortexSheets/Recovery.lean) proves convergence at full rank and closes the joint relation between tests and frames. [Quadratic](VortexSheets/Quadratic.lean) uses bounded-slope truncations and the absence of atoms to factor the resolvent pairing. [Poisson](VortexSheets/Poisson.lean), [Branch](VortexSheets/Branch.lean) and [Boundary](VortexSheets/Boundary.lean) handle signed inversion, degeneracies, and the boundary formula.

## Scope and context

For background on the symmetrized formulation and concentration, see [Schochet (1995)](https://doi.org/10.1080/03605309508821124). For the forces at the endpoints of the Prandtl–Munk sheet, see [Lopes Filho, Nussenzveig Lopes and Souza (2003)](https://doi.org/10.4310/CMS.2003.v1.n1.a6).

Lean checks implications from the stated scalar transport law. Their interpretation as a fluid model, attribution to the literature and any claim of novelty require independent assessment.
