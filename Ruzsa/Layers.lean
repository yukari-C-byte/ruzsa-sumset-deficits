import Ruzsa.Moments
import Ruzsa.Deletion
import Ruzsa.Difference
import Ruzsa.Scalar

open Finset
noncomputable section
namespace Ruzsa
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {V : ℝ}

private lemma ceil_step {a b : ℝ} (h : a ≤ b) (hi : ∃ n : ℕ, b = n) :
    (⌈a⌉₊ : ℝ) ≤ b := by
  obtain ⟨n,rfl⟩ := hi
  exact Nat.cast_le.mpr (Nat.ceil_le.mpr h)

/-- Theorem 4, equation (8). The two witnesses come from separate choices. -/
theorem rounded (ha : A.Nonempty) (hv : EnergyBound A V) :
    (∑ j ∈ Icc 2 A.card, (⌈Real.sqrt (max ((j : ℝ)^3 / V - 3 * j + 2) 0)⌉₊ : ℝ)) ≤ plus A ∧
    (∑ j ∈ Icc 2 A.card, (⌈2 * Real.sqrt (max ((j : ℝ)^3 / V - 2 * j) 0)⌉₊ : ℝ)) ≤ minus A := by
  constructor
  · apply layers ha plus _ plus_singleton
    intro B hs hj
    have hb := card_pos.mp (show 0 < B.card by omega)
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr hb)
    obtain ⟨x,hx,h⟩ := choose_plus hb
    refine ⟨x,hx,?_⟩
    rw [plus_step hx]
    apply ceil_step _ ⟨q B x,rfl⟩
    refine Real.sqrt_le_iff.mpr ⟨by positivity, max_le ?_ (sq_nonneg _)⟩
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add, mul_sub, ← mul_div_assoc, ← pow_succ']
    linarith [hv.2 B hs hb]
  · apply layers ha minus _ minus_singleton
    intro B hs hj
    have hb := card_pos.mp (show 0 < B.card by omega)
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr hb)
    obtain ⟨x,hx,h⟩ := choose_triples hb
    refine ⟨x,hx,ceil_step (le_trans ?_ (diff_step hx hj)) (diff_integral hx hj)⟩
    have ht : (B.card : ℝ)^3 / V ≤ triples B x := by
      apply le_of_mul_le_mul_left _ hp
      rw [← mul_div_assoc, ← pow_succ']
      exact (hv.2 B hs hb).trans h
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (max_le_max (sub_le_sub_right ht _) le_rfl)) (by norm_num)

theorem unrounded (ha : A.Nonempty) (hv : EnergyBound A V) :
    (∑ j ∈ Icc 2 A.card, Real.sqrt (max ((j : ℝ)^3 / V - 3 * j + 2) 0)) ≤ plus A ∧
    (∑ j ∈ Icc 2 A.card, 2 * Real.sqrt (max ((j : ℝ)^3 / V - 2 * j) 0)) ≤ minus A := by
  obtain ⟨p,m⟩ := rounded ha hv
  exact ⟨(sum_le_sum fun _ _ => Nat.le_ceil _).trans p,
         (sum_le_sum fun _ _ => Nat.le_ceil _).trans m⟩

theorem companion (ha : A.Nonempty) :
    4 * max ((A.card : ℝ)^2 - 2*(sums A).card) 0 ^ 3 / (9*(A.card : ℝ)) ≤
      ((sums A).card : ℝ) * minus A ^ 2 :=
  diff_closed _ (card_pos.mpr ha) _ _ (by exact_mod_cast support_S ha)
    (unrounded ha (energy_S ha)).2

end Ruzsa
