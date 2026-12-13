# From the paper to Lean

The [paper](paper/ruzsa-sumset-deficits.pdf) uses the same constant in both
places in Ruzsa's Conjecture 4.1. In [Statement.lean](Ruzsa/Statement.lean),
`Ruzsa.ruzsa_2008` fixes this constant **before** quantifying over the group
and the set. Its statement reads

```lean
theorem ruzsa_2008 :
    ∃ c : ℝ, c = 1/64 ∧ 0 < c ∧ ∀ (H : Type*) [AddCommGroup H] (B : Set H), B.Finite →
      let k : ℝ := B.ncard
      let D : ℝ := (B - B).ncard
      let S : ℝ := (B + B).ncard
      D < c*k^2 → c*k^5 ≤ D*(k*(k+1)/2-S)^2
```

Here `B + B` and `B - B` are mathlib's pointwise set operations. The group
may be infinite and may have torsion. The strict hypothesis rules out the
empty set. There is no lower threshold on the size of the set.

[Ruzsa.lean](Ruzsa.lean) imports all the proofs. The tables omit the
namespace `Ruzsa`. Each row identifies a proved result or a definition.
The comparison with Horváth and Ruzsa has an explicit hypothesis, given below.

## The main statements

| Paper | Lean sources and declarations | Scope |
| --- | --- | --- |
| Conjecture 4.1, (1) | [Statement](Ruzsa/Statement.lean) · `ruzsa_2008` and [Main](Ruzsa/Main.lean) · `ruzsa_explicit`, `conjecture_4_1` | The ordinary set statement above follows from the finite set inequality with $c=1/64$. |
| Theorem 1, (2) | [Statement](Ruzsa/Statement.lean) · `finite_set_bound` and [Main](Ruzsa/Main.lean) · `theorem_one` | For $k\ge2$, $(D-1)\Delta_+^2\ge (k(k-1)-2(D-1))_+^3/(9(k-1))$. |
| Theorem 1, fixed proportion | [Main](Ruzsa/Main.lean) · `fixed_theta`, `theta_bound` | For $D\le\theta k^2$ and $0<\theta<1/2$, the coefficient of $k^5$ can be taken to be $\min((1/2-\theta)^3/9,(1/2-\theta)^4)$. |
| Theorem 1, (3) | [Main](Ruzsa/Main.lean) · `small_D` | The hypothesis $D\le k^2/64$ includes equality. The conclusion is $D\Delta_+^2\ge 13k^5/512$. |
| Lemma 2, (5) and (7) | [Links](Ruzsa/Links.lean) · `link`, `links_edge`, `links_root` | The common partners of two elements give (7), then the estimate (5) for each root. A loop counts once. |
| Lemma 2, (6) | [Links](Ruzsa/Links.lean) · `links_square` and [Moments](Ruzsa/Moments.lean) · `links_lower`, `links_energy` | The first two declarations give the successive inequalities. The third combines them to bound the energy. |
| Lemma 3 | [Difference](Ruzsa/Difference.lean) · `diff_step` | For $j\ge2$ and $x\in B$, the decrease in $\Delta_-$ is at least $2\sqrt{(T_x-2j)_+}$. |
| Theorem 4, hypothesis | [Basic](Ruzsa/Basic.lean) · `EnergyBound` and [Support](Ruzsa/Support.lean) · `energy_S`, `energy_D`, `energy_min` | One $V>0$ must satisfy $\mathcal E(B)\ge \lvert B\rvert^4/V$ for **every nonempty** $B\subseteq A$. Each of $S,D,\min(S,D)$ works. |
| Theorem 4, (8) | [Layers](Ruzsa/Layers.lean) · `rounded`, `unrounded` | Each sum runs from $2$ through $k$. In `rounded` each term has its own ceiling, with the factor $2$ inside the ceiling on the difference side. The two deletion orders can differ. |
| Theorem 4, (9) | [Asymptotic](Ruzsa/Asymptotic.lean) · `layers_eventually`, `energy_liminf` | As $k\to\infty$ with $V=o(k^2)$, the lower limits of $\Delta_+\sqrt V/k^{5/2}$ and $\Delta_-\sqrt V/k^{5/2}$ are at least $2/5$ and $4/5$, respectively. Groups, sets and parameters may vary along the sequence. Lean takes the lower limits in the extended reals. |

## Corollaries and applications

| Paper | Lean sources and declarations | Scope |
| --- | --- | --- |
| Companion to (2) | [Layers](Ruzsa/Layers.lean) · `companion` and [Scalar](Ruzsa/Scalar.lean) · `diff_closed` | $S\Delta_-^2\ge4(k^2-2S)_+^3/(9k)$ for every nonempty set. |
| Small difference set | [Asymptotic](Ruzsa/Asymptotic.lean) · `small_difference_liminf` | If $k\to\infty$ and $D=o(k^2)$, then $\liminf D\Delta_+^2/k^5\ge4/25$. |
| Small sumset | [Asymptotic](Ruzsa/Asymptotic.lean) · `small_sum_liminf` | If $k\to\infty$ and $S=o(k^2)$, then $\liminf S\Delta_-^2/k^5\ge16/25$. |
| Unrestricted growth | [Statement](Ruzsa/Statement.lean) · `max_growth` | $\max(D,\Delta_+)\ge k^{5/3}/64$ for every nonempty set. |
| Sums of images | [Images](Ruzsa/Images.lean) · `joint`, `joint_collisions`, `joint_bound`, `box`, `diffs_box`, `r_box`, `energy_box`, `joint_energy` | For $r\ge1$ and two individually injective homomorphisms $P,Q:G^r\to H$, `joint_energy` proves `EnergyBound` with $V=\lvert P(A^r)+Q(A^r)\rvert^{1/r}$. |
| Integer matrices | [Matrices](Ruzsa/Matrices.lean) · `intHom`, `intHom_injective`, `matrix_energy` | Both integer square matrices are assumed to have nonzero determinant. The corresponding maps on $\mathbb Z^r$ are injective. The resulting `EnergyBound` supplies the hypothesis of (8), and of (9) under its additional growth conditions. |

## Counterexamples

| Paper | Lean sources and declarations | Scope |
| --- | --- | --- |
| The cutoff at $1/2$ | [Threshold](Ruzsa/Threshold.lean) · `symmetricExample`, `symmetric_counts`, `symmetric_limit`, `half_counterexample` | With $k=2(n+2)$ the integer sets have $D=S=k^2/2-1$ and $\Delta_+=k/2+1$. The ratio $D\Delta_+^2/k^5$ tends to zero even under the strict inequality $D<k^2/2$. |
| A proposed estimate at one root | [RootExample](Ruzsa/RootExample.lean) · `rootExample`, `middlePairs`, `root_counterexample` | For every integer $m\ge8$, the two partners of zero have $m-1$ and $m$ ordered representations in the middle interval. Thus $T_0-3j+2=m-3>4=q(0)^2$. |
| Energy of the whole set alone | [Whole](Ruzsa/Whole.lean) · `large_insert`, `interval_extend`, `energy_mono`, `interval_energy`, `interval_family` | Extending the interval $[1,m]$ preserves both deficits. The interval gives $\mathcal E(A)\ge m^4/(2m-1)$. |
| The same example, asymptotics | [WholeLimit](Ruzsa/WholeLimit.lean) · `seed`, `wholeA`, `wholeV`, `whole_spec`, `whole_pos`, `whole_small`, `totalRatio`, `total_bound`, `whole_order`, `whole_limit` | For $k=n+1$, $m=\lfloor k^{3/4}\rfloor$ and $V=k^4/\mathcal E(A)$, one has $V=o(k^2)$ while $(\Delta_++\Delta_-)\sqrt V/k^{5/2}=O(\sqrt{m/k})$ tends to zero. |
| Failure of both bounds | [Asymptotic](Ruzsa/Asymptotic.lean) · `layer_failure` and [WholeLimit](Ruzsa/WholeLimit.lean) · `whole_failure` | Both unrounded right sides eventually exceed the corresponding deficits. Taking ceilings can only increase those right sides. |

## Definitions and proof steps

The proofs work with `Finset`. In the two ordinary set statements in
[Statement.lean](Ruzsa/Statement.lean), the private lemma `cards` identifies
the three cardinalities. Classical logic supplies decidable equality there.
The deficit formulas use real arithmetic. The paper uses the difference
deficit only on nonempty sets, since the formula would give $1$ on the empty set.

| Step | Lean sources and declarations | Interpretation |
| --- | --- | --- |
| Supports and deficits | [Basic](Ruzsa/Basic.lean) · `sums`, `diffs`, `mem_sums`, `mem_diffs`, `plus`, `minus` | Both supports use the full Cartesian square. Equal summands, both orientations of differences and zero differences are included. |
| Partners | [Basic](Ruzsa/Basic.lean) · `N`, `q` and [Counting](Ruzsa/Counting.lean) · `partner_iff`, `N_symm` | A second representation must differ from both orders of the given pair. Each partner counts once, including a possible self-partner. |
| Energy | [Basic](Ruzsa/Basic.lean) · `r`, `triples`, `energy` and [Energy](Ruzsa/Energy.lean) · `energy_quad`, `energy_sums`, `energy_triples`, `energy_nonneg` | The sum of squared difference multiplicities counts ordered quadruples. It also equals the sum of squared sum multiplicities and the sum of $T_x$ over roots. |
| Zero and nonzero differences | [Counting](Ruzsa/Counting.lean) · `sum_r_mul` and [Energy](Ruzsa/Energy.lean) · `zero_mem`, `size_le_D`, `r_zero`, `r_total`, `r_off`, `energy_off` | Group ordered pairs by difference and remove the contribution of $r(0)=j$. |
| Support estimates | [Energy](Ruzsa/Energy.lean) · `cauchy`, `fiber_mass`, `fiber_sq`, `image_bound`, `diffs_mono`, `sums_mono` and [Support](Ruzsa/Support.lean) · `support_S`, `energy_nonzero` | Cauchy–Schwarz on the nonzero differences gives $j^2(j-1)^2\le(D-1)(\mathcal E(B)-j^2)$. |
| Zero sum deficit | [Sidon](Ruzsa/Sidon.lean) · `sidon`, `plus_ge_one` | For nonempty sets $\Delta_+=0$ implies $\Delta_-=0$, and $D<k^2/2$ implies $\Delta_+\ge1$. |
| Sum deletion, (4) | [Deletion](Ruzsa/Deletion.lean) · `plus_step`, `plus_integral`, `plus_nonneg` | The exact decrease is $q(x)$, including collisions between distinct doubles. |
| Difference deletion | [Difference](Ruzsa/Difference.lean) · `retained`, `overlap`, `diff_lost`, `diff_exact`, `diff_integral`, `triples_le` and [WholeLimit](Ruzsa/WholeLimit.lean) · `minus_nonneg` | The decrease is $2i+t$. The overlap accounts for differences equal to their own negatives. |
| Successive deletions | [Moments](Ruzsa/Moments.lean) · `choose_plus`, `choose_triples`, `nonzero_step`, [Deletion](Ruzsa/Deletion.lean) · `layers`, `plus_singleton`, `minus_singleton` and [Main](Ruzsa/Main.lean) · `sum_layers` | Choose a point in each subset and sum the decreases down to a singleton. |
| Finite estimates | [Scalar](Ruzsa/Scalar.lean) · `layer_sum`, `sum_closed`, `small_closed`, `theta_closed` | Algebraic telescoping gives the closed bound and its consequences. The proofs of (2), its companion and (9) use finite inequalities in place of integration. |

## Verification boundary

[Asymptotic.lean](Ruzsa/Asymptotic.lean) proves **a conditional comparison**
in `hr_liminf`. For each $n$, write $k=k_n$, $V=V_n$ and take nonnegative
values $f_n(j)$ for $1\le j\le k$. The theorem assumes the Horváth–Ruzsa
recurrence $f_n(j)-f_n(j-1)\ge\sqrt{j^3/V-2j}$ for $2\le j\le k$ with
$j^2>2V$. Under $V>0$, $k\to\infty$ and $V=o(k^2)$ it derives
$\liminf_{n\to\infty} f_n(k)\sqrt V/k^{5/2}\ge 2/5$.
Neither main theorem depends on this comparison.

The [audit](Audit.lean) inspects the project declarations. Its [type and
axiom report](evidence/audit.txt) covers the 23 public definitions and
96 public theorems. The [dependency table](evidence/proofs.tsv) lists
the other public declarations each one uses, directly or indirectly.
See the [README](README.md) for reproduction instructions.

The formalization does not reprove the historical results cited in the paper,
establish priority or provide human peer review. The optimality of the
constants in (9), attainment of the growth order and Ruzsa's separate
Conjecture 1.3 remain outside these results.
