import Ruzsa.Layers
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Filter Topology Real
open Finset
namespace Ruzsa

/-! The layer errors admit a uniform majorant 2 √V √k per layer, after
multiplication by √V. The main term telescopes by a fifth-power inequality.
Using EReal for the liminf leaves open the possibility of divergence to +∞. -/

private theorem fifth_step {j : ℝ} (hj : 1 ≤ j) :
    2/5 * j^2 * √j - 2/5 * (j-1)^2 * √(j-1) ≤ j * √j := by
  let x := √j
  let y := √(j-1)
  have hx : 0 ≤ x := sqrt_nonneg _
  have hy : 0 ≤ y := sqrt_nonneg _
  have hx' : x^2 = j := sq_sqrt (by linarith)
  have hy' : y^2 = j-1 := sq_sqrt (by linarith)
  have h : 2*(x^5 - y^5) ≤ 5*(x^2-y^2)*x^3 := by
    linarith only [mul_nonneg (sq_nonneg (x-y))
      (by positivity : 0 ≤ 3*x^3 + 6*x^2*y + 4*x*y^2 + 2*y^3)]
  rw [hx', hy', show j-(j-1) = 1 by ring] at h
  change 2/5 * j^2 * x - 2/5 * (j-1)^2 * y ≤ j * x
  rw [← hy', ← hx']
  linarith only [h]

private theorem root_error {k j V : ℝ} (hV : 0 < V) (hj : 0 ≤ j) (hjk : j ≤ k) :
    j * √j ≤ √V * √(max (j^3 / V - 3*j) 0) + 2*√V*√k := by
  have hk := hj.trans hjk
  let m := max (j^3 / V - 3*j) 0
  have hm : 0 ≤ m := le_max_right _ _
  have hu : j^3 - 3*j*V ≤ V*m := by
    calc
      _ = V * (j^3/V - 3*j) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hV.le
  apply le_of_sq_le_sq _ (by positivity)
  change (j * √j)^2 ≤ (√V * √m + 2*√V*√k)^2
  rw [add_sq, mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt hj, sq_sqrt hV.le,
    sq_sqrt hm, sq_sqrt hk]
  linarith only [hu, mul_le_mul_of_nonneg_right hjk hV.le,
    mul_nonneg hk hV.le, show 0 ≤ 2 * (√V * √m) * (2 * √V * √k) by positivity]

private theorem pow52 {k : ℝ} (hk : 0 < k) : k ^ (5/2 : ℝ) = k^2 * √k := by
  rw [show (5/2 : ℝ) = ↑(2 : ℕ) + 1/2 by norm_num, rpow_add hk, rpow_natCast, sqrt_eq_rpow]

private theorem layer_lower (k : ℕ) (V : ℝ) (hk : 1 ≤ k) (hV : 0 < V) :
    (2/5 - (k : ℝ)⁻¹ - 2*√(V/(k : ℝ)^2)) * ((k : ℝ) ^ (5/2 : ℝ)) ≤
      (∑ j ∈ Icc 2 k, √(max ((j : ℝ)^3 / V - 3*j) 0)) * √V := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  have est := layer_sum k hk (fun j => 2/5 * (j : ℝ)^2 * √j)
    (fun j => √V * √(max ((j : ℝ)^3 / V - 3*j) 0) + 2*√V*√k)
    (fun j hj => by
      obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      dsimp only
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      exact (fifth_step hj').trans (root_error hV (by positivity) (by exact_mod_cast hj₂)))
  dsimp only at est
  rw [Nat.cast_one, sqrt_one, sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul] at est
  have hcard : ((Icc 2 k).card : ℝ) ≤ k := by
    exact_mod_cast (show (Icc 2 k).card ≤ k by rw [Nat.card_Icc]; omega)
  have hs : 1 ≤ √(k : ℝ) := by simpa using sqrt_le_sqrt hk'
  rw [sqrt_div hV.le, sqrt_sq hp.le, pow52 hp]
  calc
    _ = 2/5 * (k : ℝ)^2 * √k - k * √k - k*(2*√V*√k) := by field_simp; ring
    _ ≤ _ := by
      linarith only [est, mul_le_mul_of_nonneg_right hcard
        (by positivity : 0 ≤ 2*√V*√k), one_le_mul_of_one_le_of_one_le hk' hs]

private theorem scaled_lower (k : ℕ) (V Δ c : ℝ) (hk : 1 ≤ k) (hV : 0 < V) (hc : 0 ≤ c)
    (hl : (∑ j ∈ Icc 2 k, c * √(max ((j : ℝ)^3 / V - 3*j) 0)) ≤ Δ) :
    c * (2/5 - (k : ℝ)⁻¹ - 2*√(V/(k : ℝ)^2)) ≤ Δ * √V / ((k : ℝ) ^ (5/2 : ℝ)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  apply (le_div_iff₀ (by positivity : 0 < ((k : ℝ) ^ (5/2 : ℝ)))).mpr
  rw [← Finset.mul_sum] at hl
  linarith only [mul_le_mul_of_nonneg_left (layer_lower k V hk hV) hc,
    mul_le_mul_of_nonneg_right hl (sqrt_nonneg V)]

open Asymptotics

private theorem lower_estimates (k : ℕ) (V p m : ℝ) (hk : 1 ≤ k) (hv : 0 < V)
    (hl : (∑ j ∈ Icc 2 k, √(max ((j : ℝ)^3/V - 3*j + 2) 0)) ≤ p ∧
          (∑ j ∈ Icc 2 k, 2 * √(max ((j : ℝ)^3/V - 2*j) 0)) ≤ m) :
    2/5 - (k : ℝ)⁻¹ - 2*√(V/(k : ℝ)^2) ≤ p * √V / (k : ℝ)^(5/2 : ℝ) ∧
    2 * (2/5 - (k : ℝ)⁻¹ - 2*√(V/(k : ℝ)^2)) ≤ m * √V / (k : ℝ)^(5/2 : ℝ) := by
  constructor
  · rw [← one_mul (2/5 - (k : ℝ)⁻¹ - 2*√(V/(k : ℝ)^2))]
    apply scaled_lower k V p 1 hk hv (by norm_num)
    apply le_trans _ hl.1
    apply sum_le_sum
    intro j hj
    rw [one_mul]
    exact sqrt_le_sqrt (max_le_max (by linarith) (le_refl _))
  · apply scaled_lower k V m 2 hk hv (by norm_num)
    apply le_trans _ hl.2
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (max_le_max (by linarith [Nat.cast_nonneg (α := ℝ) j]) (le_refl _))) (by norm_num)

variable {k : ℕ → ℕ} {V p m : ℕ → ℝ}

private theorem lower_tendsto (hk : Tendsto k atTop atTop)
    (ho : V =o[atTop] fun n => (k n : ℝ)^2) :
    Tendsto (fun n => 2/5 - (k n : ℝ)⁻¹ - 2*√(V n/(k n : ℝ)^2)) atTop (𝓝 (2/5)) := by
  have hzero : Tendsto (fun n => (k n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
  simpa using ((tendsto_const_nhds (x := (2/5 : ℝ))).sub hzero).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul ho.tendsto_div_nhds_zero.sqrt)

/-- The real epsilon form of (9), depending only on the two unrounded layer sums. -/
theorem layers_eventually (hk : Tendsto k atTop atTop)
    (ho : V =o[atTop] fun n => (k n : ℝ)^2) (hv : ∀ n, 0 < V n)
    (hl : ∀ n, (∑ j ∈ Icc 2 (k n), √(max ((j : ℝ)^3/V n - 3*j + 2) 0)) ≤ p n ∧
               (∑ j ∈ Icc 2 (k n), 2 * √(max ((j : ℝ)^3/V n - 2*j) 0)) ≤ m n)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 2/5 - ε ≤ p n * √(V n) / (k n : ℝ)^(5/2 : ℝ) ∧
      4/5 - ε ≤ m n * √(V n) / (k n : ℝ)^(5/2 : ℝ) := by
  have hlim := lower_tendsto hk ho
  filter_upwards [hk.eventually (eventually_ge_atTop 1),
    hlim.eventually (lt_mem_nhds (by linarith : (2/5 : ℝ) - ε/2 < 2/5))] with n hn hne
  obtain ⟨h₁,h₂⟩ := lower_estimates _ _ _ _ hn (hv n) (hl n)
  constructor <;> linarith

/-- Both unrounded inequalities fail eventually when the combined
normalized deficit tends to zero under the small-scale assumption. -/
theorem layer_failure (hk : Tendsto k atTop atTop)
    (ho : V =o[atTop] fun n => (k n : ℝ)^2)
    (hv : ∀ n, 0 < V n) (hp : ∀ n, 0 ≤ p n) (hm : ∀ n, 0 ≤ m n)
    (ht : Tendsto (fun n => (p n + m n) * √(V n) / (k n : ℝ)^(5/2 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      p n < (∑ j ∈ Icc 2 (k n), √(max ((j : ℝ)^3/V n - 3*j + 2) 0)) ∧
      m n < (∑ j ∈ Icc 2 (k n), 2 * √(max ((j : ℝ)^3/V n - 2*j) 0)) := by
  let P := fun n => ∑ j ∈ Icc 2 (k n), √(max ((j : ℝ)^3/V n - 3*j + 2) 0)
  let M := fun n => ∑ j ∈ Icc 2 (k n), 2 * √(max ((j : ℝ)^3/V n - 2*j) 0)
  have hlow := layers_eventually (p := P) (m := M) hk ho hv (fun _ => ⟨le_rfl,le_rfl⟩)
    (1/5) (by norm_num)
  filter_upwards [hlow, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/5))]
    with n hl hu
  have haux (x : ℝ) (hx : 1/5 ≤ x * √(V n) / (k n : ℝ)^(5/2 : ℝ)) : p n + m n < x := by
    by_contra! h
    exact (not_lt_of_ge (hx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)) (by positivity)))) hu
  exact ⟨(le_add_of_nonneg_right (hm n)).trans_lt
            (haux (P n) (le_trans (by norm_num) hl.1)),
         (le_add_of_nonneg_left (hp n)).trans_lt
            (haux (M n) (le_trans (by norm_num) hl.2))⟩

private theorem liminf_eps {c : ℝ} {f : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, c - ε ≤ f n) :
    (c : EReal) ≤ liminf (fun n => (f n : EReal)) atTop := by
  have ht : Tendsto (fun ε : ℝ => c - ε) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := c)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)))
  apply le_of_tendsto (EReal.tendsto_coe.mpr ht)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact le_liminf_of_le (h := (h ε hε).mono (fun n hn => EReal.coe_le_coe_iff.mpr hn))

private theorem square_eps {c : ℝ} {f : ℕ → ℝ} (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, c - ε ≤ f n) :
    ((c^2 : ℝ) : EReal) ≤ liminf (fun n => ((f n ^ 2 : ℝ) : EReal)) atTop := by
  apply liminf_eps
  intro ε he
  let δ := min c (ε/(2*c))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hl : 0 ≤ c - δ := sub_nonneg.mpr (min_le_left _ _)
  have hu : δ * (2*c) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [h δ hd] with n hn
  exact le_trans (by linarith only [hu, sq_nonneg δ]) (pow_le_pow_left₀ hl hn 2)

private theorem square_ratio (Δ V k : ℝ) (hv : 0 < V) (hk : 0 < k) :
    (Δ * √V / k^(5/2 : ℝ))^2 = V * Δ^2 / k^5 := by
  rw [pow52 hk, div_pow, mul_pow, mul_pow, sq_sqrt hv.le, sq_sqrt hk.le]
  ring

variable {G : ℕ → Type*} [∀ n, AddCommGroup (G n)] [∀ n, DecidableEq (G n)]
  {A : ∀ n, Finset (G n)}

private theorem deficit_eps
    (ha : ∀ n, (A n).Nonempty) (hv : ∀ n, EnergyBound (A n) (V n))
    (hk : Tendsto (fun n => (A n).card) atTop atTop)
    (ho : V =o[atTop] fun n => ((A n).card : ℝ)^2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      2/5 - ε ≤ plus (A n) * √(V n) / ((A n).card : ℝ)^(5/2 : ℝ) ∧
      4/5 - ε ≤ minus (A n) * √(V n) / ((A n).card : ℝ)^(5/2 : ℝ) :=
  layers_eventually (p := fun n => plus (A n)) (m := fun n => minus (A n)) hk ho
    (fun n => (hv n).1) (fun n => unrounded (ha n) (hv n)) ε he

/-- Theorem 4, equation (9). Both the ambient group and the set can vary. -/
theorem energy_liminf
    (ha : ∀ n, (A n).Nonempty) (hv : ∀ n, EnergyBound (A n) (V n))
    (hk : Tendsto (fun n => (A n).card) atTop atTop)
    (ho : V =o[atTop] fun n => ((A n).card : ℝ)^2) :
    ((2/5 : ℝ) : EReal) ≤ liminf
      (fun n => ((plus (A n) * √(V n) / ((A n).card : ℝ)^(5/2 : ℝ) : ℝ) : EReal)) atTop ∧
    ((4/5 : ℝ) : EReal) ≤ liminf
      (fun n => ((minus (A n) * √(V n) / ((A n).card : ℝ)^(5/2 : ℝ) : ℝ) : EReal)) atTop := by
  constructor
  · apply liminf_eps
    exact fun ε he => (deficit_eps ha hv hk ho ε he).mono (fun _ h => h.1)
  · apply liminf_eps
    exact fun ε he => (deficit_eps ha hv hk ho ε he).mono (fun _ h => h.2)

/-- The sumset-deficit corollary under the small difference-set hypothesis. -/
theorem small_difference_liminf
    (ha : ∀ n, (A n).Nonempty) (hk : Tendsto (fun n => (A n).card) atTop atTop)
    (ho : (fun n => ((diffs (A n)).card : ℝ)) =o[atTop] fun n => ((A n).card : ℝ)^2) :
    ((4/25 : ℝ) : EReal) ≤ liminf
      (fun n => ((((diffs (A n)).card : ℝ) * plus (A n)^2 /
        ((A n).card : ℝ)^5 : ℝ) : EReal)) atTop := by
  have hv := fun n => energy_D (ha n)
  have h := square_eps (f := fun n => plus (A n) * √((diffs (A n)).card : ℝ) /
    ((A n).card : ℝ)^(5/2 : ℝ)) (by norm_num : (0 : ℝ) < 2/5)
    (fun ε he => (deficit_eps ha hv hk ho ε he).mono (fun _ he' => he'.1))
  have hpos (n : ℕ) : 0 < ((A n).card : ℝ) := by exact_mod_cast (card_pos.mpr (ha n))
  have hsq (n : ℕ) := square_ratio (plus (A n)) _ _ (hv n).1 (hpos n)
  simpa only [hsq, show (2/5 : ℝ)^2 = 4/25 by norm_num] using h

/-- The difference-deficit corollary under the small sumset hypothesis. -/
theorem small_sum_liminf
    (ha : ∀ n, (A n).Nonempty) (hk : Tendsto (fun n => (A n).card) atTop atTop)
    (ho : (fun n => ((sums (A n)).card : ℝ)) =o[atTop] fun n => ((A n).card : ℝ)^2) :
    ((16/25 : ℝ) : EReal) ≤ liminf
      (fun n => ((((sums (A n)).card : ℝ) * minus (A n)^2 /
        ((A n).card : ℝ)^5 : ℝ) : EReal)) atTop := by
  have hv := fun n => energy_S (ha n)
  have h := square_eps (f := fun n => minus (A n) * √((sums (A n)).card : ℝ) /
    ((A n).card : ℝ)^(5/2 : ℝ)) (by norm_num : (0 : ℝ) < 4/5)
    (fun ε he => (deficit_eps ha hv hk ho ε he).mono (fun _ he' => he'.2))
  have hpos (n : ℕ) : 0 < ((A n).card : ℝ) := by exact_mod_cast (card_pos.mpr (ha n))
  have hsq (n : ℕ) := square_ratio (minus (A n)) _ _ (hv n).1 (hpos n)
  simpa only [hsq, show (4/5 : ℝ)^2 = 16/25 by norm_num] using h

/-- Telescoping the positive range of the recurrence in Horváth–Ruzsa
(2016), equation (3). Below the cutoff we only need nonnegativity. -/
private theorem hr_telescope (k : ℕ) (V : ℝ) (f : ℕ → ℝ) (hk : 1 ≤ k)
    (hv : 0 < V) (h₀ : ∀ j ∈ Icc 1 k, 0 ≤ f j)
    (hr : ∀ j ∈ Icc 2 k, 2*V < (j : ℝ)^2 →
      √((j : ℝ)^3 / V - 2*j) ≤ f j - f (j-1)) :
    (∑ j ∈ Icc 2 k, √(max ((j : ℝ)^3 / V - 2*j) 0)) ≤ f k := by
  let g (j : ℕ) := if 2*V < (j : ℝ)^2 then f j else 0
  have hg {j : ℕ} (hj : j ∈ Icc 1 k) : 0 ≤ g j ∧ g j ≤ f j := by
    have hj' := h₀ j hj
    dsimp [g]
    split <;> simp [hj']
  have step (j : ℕ) (hj : j ∈ Icc 2 k) :
      -g j - -g (j-1) ≤ -√(max ((j : ℝ)^3 / V - 2*j) 0) := by
    have ⟨h₁,h₂⟩ := mem_Icc.mp hj
    have hp : 0 ≤ (j : ℝ) := by positivity
    by_cases ht : 2*V < (j : ℝ)^2
    · have hz : 0 ≤ (j : ℝ)^3/V - 2*j := by
        apply sub_nonneg.mpr
        apply (le_div_iff₀ hv).mpr
        linarith only [mul_le_mul_of_nonneg_left ht.le hp]
      have hj' : g j = f j := if_pos ht
      rw [max_eq_left hz, hj']
      linarith only [hr j hj ht, (hg (mem_Icc.mpr (by omega : 1 ≤ j-1 ∧ j-1 ≤ k))).2]
    · have hz : (j : ℝ)^3/V - 2*j ≤ 0 := by
        apply sub_nonpos.mpr
        apply (div_le_iff₀ hv).mpr
        linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt ht) hp]
      have hj' : g j = 0 := if_neg ht
      have hd : ((↑(j-1 : ℕ)) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
      have hl : g (j-1) = 0 := if_neg (not_lt.mpr
        ((pow_le_pow_left₀ (by positivity) hd 2).trans (le_of_not_gt ht)))
      simp [hz, hj', hl, max_eq_right hz]
  have h := layer_sum k hk (fun j => -g j)
    (fun j => -√(max ((j : ℝ)^3 / V - 2*j) 0)) step
  rw [sum_neg_distrib] at h
  linarith only [h, (hg (mem_Icc.mpr ⟨le_rfl,hk⟩)).1, (hg (mem_Icc.mpr ⟨hk,le_rfl⟩)).2]

/-- Conditional comparison in “Constants and scope”. Here V is the
upper bound on the sumset size, f n j the j-point minimum for this bound.
The recurrence is an explicit hypothesis, not an imported axiom. -/
theorem hr_liminf (f : ℕ → ℕ → ℝ)
    (hk : Tendsto k atTop atTop) (ho : V =o[atTop] fun n => (k n : ℝ)^2)
    (hv : ∀ n, 0 < V n) (h₀ : ∀ n, ∀ j ∈ Icc 1 (k n), 0 ≤ f n j)
    (hr : ∀ n, ∀ j ∈ Icc 2 (k n), 2*V n < (j : ℝ)^2 →
      √((j : ℝ)^3 / V n - 2*j) ≤ f n j - f n (j-1)) :
    ((2/5 : ℝ) : EReal) ≤ liminf
      (fun n => ((f n (k n) * √(V n) / (k n : ℝ)^(5/2 : ℝ) : ℝ) : EReal)) atTop := by
  apply liminf_eps
  intro ε he
  have hlim := lower_tendsto hk ho
  filter_upwards [hk.eventually (eventually_ge_atTop 1),
    hlim.eventually (lt_mem_nhds (by linarith : (2/5 : ℝ) - ε < 2/5))] with n hn hne
  apply le_trans (le_of_lt hne)
  rw [← one_mul (2/5 - (k n : ℝ)⁻¹ - 2*√(V n/(k n : ℝ)^2))]
  apply scaled_lower (k n) (V n) _ 1 hn (hv n) (by norm_num)
  apply le_trans _ (hr_telescope _ _ (f n) hn (hv n) (h₀ n) (hr n))
  apply sum_le_sum
  intro j hj
  rw [one_mul]
  exact sqrt_le_sqrt (max_le_max (by linarith [Nat.cast_nonneg (α := ℝ) j]) le_rfl)

end Ruzsa
