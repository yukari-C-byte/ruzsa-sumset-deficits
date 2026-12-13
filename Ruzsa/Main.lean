import Ruzsa.Moments
import Ruzsa.Sidon
import Ruzsa.Scalar

noncomputable section
namespace Ruzsa
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

theorem sum_layers (ha : A.Nonempty) :
    (∑ j ∈ Icc 2 A.card, Real.sqrt (((j : ℝ)-1) *
       max ((j : ℝ)*(j-1)-2*((diffs A).card-1:ℝ)) 0)) ≤
       Real.sqrt ((diffs A).card-1:ℝ) * plus A := by
  have hd : (1:ℝ) ≤ (diffs A).card := by
    exact_mod_cast (show 1 ≤ (diffs A).card from (card_pos.mpr ha).trans_le (size_le_D ha))
  apply layers ha (fun B => Real.sqrt ((diffs A).card-1:ℝ) * plus B) _
    (fun x => by simp only [plus_singleton, mul_zero])
  intro B hs hj
  obtain ⟨x,hx,h⟩ := nonzero_step hs hj
  refine ⟨x,hx,?_⟩
  rw [← mul_sub,plus_step hx,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hd)]
  exact ⟨by positivity, h⟩

/-- Theorem 1, equation (2). The ambient group need not be finite. -/
theorem theorem_one (hk : 2 ≤ A.card) :
    max ((A.card : ℝ)*(A.card-1)-2*((diffs A).card-1:ℝ)) 0 ^ 3 / (9*((A.card : ℝ)-1)) ≤
      ((diffs A).card-1:ℝ) * plus A ^ 2 := by
  have ha := card_pos.mp (show 0 < A.card by omega)
  have hd : (1:ℝ) ≤ (diffs A).card := by
    exact_mod_cast (show 1 ≤ (diffs A).card from (card_pos.mpr ha).trans_le (size_le_D ha))
  exact sum_closed _ hk _ _ (sub_nonneg.mpr hd) (sum_layers ha)

theorem small_D (ha : A.Nonempty) (hs : ((diffs A).card : ℝ) ≤ (A.card : ℝ)^2 / 64) :
    13 * (A.card : ℝ)^5 / 512 ≤ ((diffs A).card : ℝ) * plus A ^ 2 := by
  have hd : (A.card : ℝ) ≤ (diffs A).card := Nat.cast_le.mpr (size_le_D ha)
  have hk : 2 ≤ A.card := by
    by_contra! hh
    have hn := card_pos.mpr ha
    have he : (A.card : ℝ) = 1 := by exact_mod_cast (show A.card = 1 by omega)
    rw [he] at hd hs
    linarith
  exact small_closed _ hk _ _ hd hs (theorem_one hk)

theorem fixed_theta (ha : A.Nonempty) {θ : ℝ} (ht : θ < 1/2)
    (hs : ((diffs A).card : ℝ) ≤ θ * (A.card : ℝ)^2) :
    min ((1/2-θ)^3 / 9) ((1/2-θ)^4) * (A.card : ℝ)^5 ≤ ((diffs A).card : ℝ) * plus A ^ 2 := by
  have hd : (A.card : ℝ) ≤ (diffs A).card := Nat.cast_le.mpr (size_le_D ha)
  have hn := card_pos.mpr ha
  have hh : ((diffs A).card : ℝ) < (A.card : ℝ)^2/2 := by
    linarith [mul_lt_mul_of_pos_right ht (show 0 < (A.card : ℝ)^2 by positivity)]
  have hk : 2 ≤ A.card := by
    by_contra! h
    have he : (A.card : ℝ) = 1 := by exact_mod_cast (show A.card = 1 by omega)
    rw [he] at hd hh
    linarith
  exact theta_closed _ hk _ _ _ ht hd (plus_ge_one ha hh) hs (theorem_one hk)

/-- The same numerical constant is used twice, even without a nonemptiness hypothesis. -/
theorem ruzsa_explicit (A : Finset G)
    (hs : ((diffs A).card : ℝ) < (1/64:ℝ) * (A.card : ℝ)^2) :
    (1/64:ℝ) * (A.card : ℝ)^5 ≤ ((diffs A).card : ℝ) * plus A ^ 2 := by
  have ha : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hs
    simp [diffs] at hs
  linarith only [small_D ha (by linarith), pow_nonneg (Nat.cast_nonneg (α := ℝ) A.card) 5]

/-- Ruzsa (2008), Conjecture 4.1. One witness precedes all group quantifiers. -/
theorem conjecture_4_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ (H : Type*) [AddCommGroup H] [DecidableEq H] (B : Finset H),
      ((diffs B).card : ℝ) < c * (B.card : ℝ)^2 →
        c * (B.card : ℝ)^5 ≤ ((diffs B).card : ℝ) * plus B ^ 2 :=
  ⟨1/64, by norm_num, fun _ _ _ => ruzsa_explicit⟩

theorem theta_bound {θ : ℝ} (ht : θ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (H : Type*) [AddCommGroup H] [DecidableEq H] (B : Finset H),
      B.Nonempty → ((diffs B).card : ℝ) ≤ θ * (B.card : ℝ)^2 →
        c * (B.card : ℝ)^5 ≤ ((diffs B).card : ℝ) * plus B ^ 2 := by
  have hp := sub_pos.mpr ht
  exact ⟨min ((1/2-θ)^3 / 9) ((1/2-θ)^4), lt_min (by positivity) (by positivity),
    fun _ _ _ _ ha => fixed_theta ha ht⟩

end Ruzsa
