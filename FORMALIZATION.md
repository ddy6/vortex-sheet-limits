# Lean verification of straight vortex-sheet limits

The [statement of Theorem 2](README.md#theorem-2-straight-limits) and its [assembled proof](VortexSheets/StraightLimits.lean#L34) concern nonzero atomless signed measures on a line. The [converse](VortexSheets/StraightLimits.lean#L86) constructs a sequence for every admissible semicircle. The [classification section](#the-classification-theorem) explains the inputs and the relation to the more general parametrization in Lean.

[Exclusion.lean](VortexSheets/Exclusion.lean) proves `no_prandtl_munk_limit` and its patch specialization `no_prandtl_munk_patch_limit`. The latter explicitly tests convergence of planar area integrals to the singular density on the horizontal segment of length two. Amplitude, support, translation, and rotation may vary with the index. The target strength must be nonzero. [Patches.lean](VortexSheets/Patches.lean) gives the stronger explicit result `no_prandtl_munk_signed_patches` for finite sums of either sign, with one frame for the combined vorticity at each index.

The topology matters. If a sequence of relative equilibria converges to a nonzero Prandtl–Munk sheet against smooth compactly supported tests, `prandtl_munk_variation_tendsto_atTop` proves that its total absolute vorticity tends to infinity. The theorem leaves existence under this weaker convergence undecided.

## Reproduce the check

Start with a fresh checkout and use [elan](https://lean-lang.org/install/manual/) with the pinned [toolchain](lean-toolchain) and [manifest](lake-manifest.json). The project uses Lean 4.24.0 and the matching mathlib release. With elan installed in its usual location, run these commands from the project root.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' VortexSheets/*.lean | sort -u)
lake build
lake env lean Check.lean
sed 's/#print axioms/#check/' Check.lean | lake env lean --stdin
lake env lean --run ReplayProject.lean
```

The cache step downloads precompiled dependencies. `lake build` compiles the proof library from source. [Check.lean](Check.lean) prints the axioms used by each of 62 selected declarations. Each should report `propext`, `Classical.choice` and `Quot.sound`. The `sed` command prints their types so you can inspect the hypotheses and conclusions.

### Kernel replay

[ReplayProject.lean](ReplayProject.lean) reads the compiled files under `.lake/build/lib/lean` after the build. It follows imports from [VortexSheets.lean](VortexSheets.lean) and checks that every Lean source under [VortexSheets/](VortexSheets/) is reached. It rejects missing files, project axioms, unsafe or partial declarations, and split module files.

The driver also requires 13 named theorems in the project input and in the environment returned by each replay. These include the signed-measure identities, the simultaneous bounds, the convergence of the frame fields, both directions of Theorem 2 and the Prandtl–Munk results. This catches an omitted theorem even if someone removes its source file and its import together. This check verifies names and declaration kinds. Use the printed types above to check the precise hypotheses and conclusions.

The script imports the external dependencies into a fresh environment and calls Lean's `Environment.replay` on the project declarations. Each pass uses the same pinned Lean kernel as the build. The external libraries, including mathlib, remain trusted compiled inputs. Run the build first to establish which sources produced the files being replayed.

For this revision, expect **64 modules and 924 distinct constants**, including generated declarations. Eight additional occurrences share theorem names. The script checks that their types, universe parameters and declaration groups agree, then replays every occurrence in three passes with 0, 7 and 1 replacements. After each pass it follows dependencies from all project constants and requires the union of their axioms to be exactly the three listed above. Success ends with `All kernel replays finished.`

## The four-test obstruction

For a test $\phi$, write the four entries of its row as

~~~math
R_\phi(\mu)=\left(\int\phi_x\,d\mu,\ \int\phi_y\,d\mu,\,
\int(x\phi_y-y\phi_x)\,d\mu,\ Q_\phi(\mu)\right).
~~~

The fourth entry uses the [symmetrized interaction](VortexSheets/Kernel.lean) with $z^\perp=(-z_2,z_1)$,

~~~math
Q_\phi(\mu)=\frac{1}{4\pi}\iint_{p\ne q}
\frac{(\nabla\phi(p)-\nabla\phi(q))\cdot(p-q)^\perp}{|p-q|^2}
\,d\mu(p)\,d\mu(q).
~~~

The kernel is zero on the diagonal. A table is **compatible** if its last column is a single real linear combination of the first three columns. In fluid terms all four equations must use the same rigid motion. Different tables may use different motions.

The four smooth compactly supported tests agree near $[-1,1]\times\lbrace 0\rbrace$ with $x^2/2$, $y$, $xy$ and $x^3y$, in that order. For an atomless sheet supported on this segment with zero total circulation, write $M_j=\int x^j\thinspace\mathrm{d}\lambda$, $m=M_1$ and $\kappa=1/(4\pi)$. The table becomes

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
| [Obstruction](VortexSheets/Obstruction.lean) | The actual angular integral satisfies those laws, including one-point invariance. The zero-mass obstruction requires a nonzero first moment. |
| [PrandtlMunk](VortexSheets/PrandtlMunk.lean) | The main statement `prandtl_munk_density_separation` uses the singular density directly and assumes only $\alpha\ne0$. Its conclusion concerns the closure of tables in a finite-dimensional real space. |

## From Euler transport to the table

[TransportBase](VortexSheets/TransportBase.lean) defines `Equilibrium` for a measurable, pointwise bounded, compactly supported representative. The velocity is the whole-plane Biot–Savart integral. `Stationary` tests the velocity minus the supplied rigid field against the derivative of every smooth compactly supported scalar test, weighted by the vorticity. [Transport](VortexSheets/Transport.lean) derives the symmetrized formula by absolute integrability and oddness. [Rows](VortexSheets/Rows.lean) defines `WeakLimit` using every real continuous test vanishing at infinity. [Charge](VortexSheets/Charge.lean) represents a signed target by an integrable weight and a measurable map into the plane.

The kernel can have direction-dependent limits at the diagonal. The proof in [Approximation](VortexSheets/Approximation.lean) modifies each test on sufficiently late approximants so that its row approaches the target row.

1. [Variation](VortexSheets/Variation.lean) derives a uniform absolute mass bound $M$ using the uniform boundedness principle. [VariationSmooth](VortexSheets/VariationSmooth.lean) proves the converse characterization by smooth tests with this bound.
2. [Heavy](VortexSheets/Heavy.lean) considers any ultrafilter refining the tails. At any positive threshold $\tau$, finitely many centers can carry more than $\tau$ absolute mass in every neighborhood along the filter. Disjoint balls give the count. [Flatten](VortexSheets/Flatten.lean) modifies a test to be affine near those centers, keeping a fixed compact support bound and a fixed gradient Lipschitz constant $C$.
3. [Near](VortexSheets/Near.lean) bounds the error from removing the near-diagonal part by $M\kappa C\tau$. For each sufficiently small positive cutoff radius, the estimate holds on a set of indices belonging to the ultrafilter. The modified gradient is either constant throughout a small ball or the ball has absolute mass at most $\tau$. [Product](VortexSheets/Product.lean) passes the fixed continuous cutoff to the limit using finite uniform approximations of its slices. [RowLimit](VortexSheets/RowLimit.lean) uses dominated convergence on the fixed target.
4. [JointApproximation](VortexSheets/JointApproximation.lean) intersects finitely many tails and combines the support and gradient bounds. [WeakLimit](VortexSheets/WeakLimit.lean) applies the result to equilibria. For every tolerance, each sufficiently late index admits a full table of modified tests with the required accuracy and the actual generator at that index. This proves closure without a bound on the generators. [PMTests](VortexSheets/PMTests.lean) and [PMCharge](VortexSheets/PMCharge.lean) identify the compact tests and the signed target used in `pm_planar_table`.

At full rank, [Recovery](VortexSheets/Recovery.lean) proves convergence of the supplied frames. For any convergent frames, `WeakLimit.solvesRow_of_tendsto` passes the scalar identity to the target and `WeakLimit.tendsto_interaction_of_tendsto` proves convergence of $Q$ for every unchanged test. Neither implication needs an atomless target. The [frame estimate](VortexSheets/FrameFields.lean#L20) turns coefficient convergence into compact-uniform convergence of the prescribed rigid fields. Convergence of the induced fluid velocities is a separate question.

The plane in Lean uses the maximum norm for neighborhoods and estimates. The physical denominator is the squared Euclidean length. The factor $\kappa=1/(4\pi)$ includes the factor of one half from symmetrization.

### What the approximation theorems guarantee

The target in these results is a signed `Charge` and may have atoms. A modified test can depend on the index and the tolerance.

| Declaration | Conclusion |
| --- | --- |
| [`joint_approximation`](VortexSheets/JointApproximation.lean#L19) | Theorem 3. For a finite family, the same modified tests satisfy the row estimates, support and regularity bounds together. At an equilibrium they satisfy the row equations for any supplied frame of that equilibrium. |
| [`exists_controlled_approximation`](VortexSheets/Approximation.lean) | The single-test estimate with compact support and a Lipschitz bound chosen before the densities, signed target and tolerance. |
| [`WeakLimit.eventually_approx`](VortexSheets/Approximation.lean) | For weak-* convergent integrable Borel densities, one smooth compactly supported test and any positive tolerance, every sufficiently late index admits a modified test with row error below that tolerance. |
| [`WeakLimit.approximate_tests`](VortexSheets/WeakLimit.lean) | For equilibria, the row estimates hold simultaneously for a finite family. All modified rows at a given index satisfy the equation in the supplied frame. |
| [`WeakLimit.approximate_subsequence`](VortexSheets/WeakLimit.lean) | Along any prescribed strictly increasing subsequence of equilibria, suitable indices occur arbitrarily late. |
| [`exists_affine_flattening`](VortexSheets/Flatten.lean) | For a fixed test, one compact support bound and one gradient Lipschitz bound work for every finite set of centers and every positive tolerance. The modified test is affine near the centers and uniformly close in value and first derivative. |

In `joint_approximation` the original family fixes one compact set and one Lipschitz constant. Given any positive tolerance $\varepsilon$, at every sufficiently late index the row error is strictly below $\varepsilon$ in the maximum norm, and the value and first derivative errors are each at most $\varepsilon/4$ uniformly. For a scalar derivative, the operator norm on the maximum-norm plane dominates the Euclidean gradient norm. The stated bounds therefore suffice for the Euclidean estimates as well. The subsequence statement does not extract a limiting variation measure or estimate a defect by the sum of squared atomic masses.

## The classification theorem

### Theorem 2 in integral form

In [`straight_limits`](VortexSheets/StraightLimits.lean#L34), represent the target in line coordinates by its finite, mutually singular Jordan parts $P,N$. Assume that $P+N$ has no atoms and that $P(s)\ne N(s)$ for some Borel set $s$. This allows equal total masses at the outset. The hypothesis on the approximants is convergence of the planar integrals against all continuous tests vanishing at infinity, with one actual equilibrium equation per index.

[SignedLine](VortexSheets/SignedLine.lean) constructs the measurable sign for the pair with respect to $P+N$. It proves the signed integral and Borel-set identities and shows that the unequal masses on $s$ imply nonvanishing on a continuous compactly supported test. Choosing coordinates on the supporting line and supplying the Jordan parts are the external representation steps.

The conclusion gives the density on every Borel set, signed mass $\pi\Omega R^2$, uniqueness of the parameters, convergence of the original frame triples and uniform convergence of the prescribed fields on every compact set. [FrameFields](VortexSheets/FrameFields.lean) bounds the field error on a ball centered at the origin by the translation error plus its radius times the angular speed error.

The same theorem supplies a realizing sequence for the recovered measure. Independently, [`straight_limits_converse`](VortexSheets/StraightLimits.lean#L86) starts with any line placement, center, positive radius and spin. It proves stationarity of each patch and weak-* convergence to the specified profile. Zero spin is allowed in this construction and gives the zero measure.

### Parametrized line data

[Realization](VortexSheets/Realization.lean) defines the inputs to [Classification](VortexSheets/Classification.lean). For `l : LineData X` and an oriented Euclidean coordinate system `T : Rigid`, the map `l.placed T` evaluates a test on the line $x\mapsto T(x,0)$. The definition of `Attainable` quantifies over sequences of equilibria and their actual generators. The definition of `Represents` compares integrals against all real $C_0$ functions of the line coordinate.

- `LineData.Nonzero.classification` proves attainability if and only if the data represent $2\omega\sqrt{R^2-(x-c)^2}$ on the segment, with positive radius $R$ and $\omega\ne0$. The real square root in Lean returns zero on negative inputs.
- `LineData.Nonzero.classify` also gives circulation $\pi\omega R^2$ and convergence of the full sequence of supplied frame coefficients to rotation at speed $\omega$ about $T(c,0)$. `LineData.Nonzero.generator_limit` uses uniqueness of the parameters when the profile is specified.
- In [Realization](VortexSheets/Realization.lean), `LineData.Represents.realize` proves weak-* convergence of the explicit `Rigid.patchSequence`. The theorem `Rigid.patch_equilibrium` proves stationarity at every index of that same sequence. The proof of `LineData.Represents.attainable` combines them. [EllipseVelocity](VortexSheets/EllipseVelocity.lean) computes the interior velocity, [Kirchhoff](VortexSheets/Kirchhoff.lean) proves the transport equation and [Marginal](VortexSheets/Marginal.lean) evaluates slices and proves convergence.

[Line](VortexSheets/Line.lean) uses a measurable, integrable real weight and a measurable real coordinate on an s-finite positive base measure. Each coordinate fiber must have zero base measure. Nonvanishing means that some continuous compactly supported test has nonzero integral. [LineBasic](VortexSheets/LineBasic.lean) includes projection of an axis-supported diffuse charge. [ProfileMeasure](VortexSheets/ProfileMeasure.lean) extends profile equality to every Borel set.

The construction `signedLine` uses the identity coordinate on the real line. For other parametrizations the condition on the base measure matters. Cancellation can make the signed mass of a fiber zero even when the base measure of that fiber is positive.

[LineFrame](VortexSheets/LineFrame.lean) constructs an invertible minor. [Recovery](VortexSheets/Recovery.lean) proves convergence at full rank and shows that the relation between rows and frames is closed. [Quadratic](VortexSheets/Quadratic.lean) uses bounded-slope truncations and the absence of atoms to factor the resolvent pairing. [Poisson](VortexSheets/Poisson.lean), [Branch](VortexSheets/Branch.lean) and [Boundary](VortexSheets/Boundary.lean) handle signed inversion, degeneracies, and the boundary formula.

## Scope and context

For background on the symmetrized formulation and concentration, see [Schochet (1995)](https://doi.org/10.1080/03605309508821124). For the forces at the endpoints of the Prandtl–Munk sheet, see [Lopes Filho, Nussenzveig Lopes and Souza (2003)](https://doi.org/10.4310/CMS.2003.v1.n1.a6).

Lean checks implications from the stationary scalar transport law. The time-dependent fluid interpretation, a geometric characterization of rank by rotational symmetry, examples of discontinuity and deductions from earlier papers lie outside these checks. Attribution and historical priority require separate assessment.
