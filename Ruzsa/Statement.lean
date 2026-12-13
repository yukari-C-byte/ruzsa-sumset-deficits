import Ruzsa.Main
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Public formulations using ordinary finite sets and mathlib pointwise operations.
There is no hypothesis of decidable equality on the group in these statements. -/
namespace Ruzsa
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] {A : Set G}

private theorem cards [DecidableEq G] (h : A.Finite) :
    A.ncard = h.toFinset.card ∧
    (A + A).ncard = (sums h.toFinset).card ∧
    (A - A).ncard = (diffs h.toFinset).card := by
  have hs : A + A = (sums h.toFinset : Set G) := by
    ext z
    simp only [Set.mem_add, Finset.mem_coe, mem_sums, Set.Finite.mem_toFinset]
  have hd : A - A = (diffs h.toFinset : Set G) := by
    ext z
    simp only [Set.mem_sub, Finset.mem_coe, mem_diffs, Set.Finite.mem_toFinset]
  rw [hs,hd,Set.ncard_eq_toFinset_card A h]
  simp

/-- Equation (2), with all definitions expanded. -/
theorem finite_set_bound (h : A.Finite) (hk : 2 ≤ A.ncard) :
    let k : ℝ := A.ncard
    let D : ℝ := (A - A).ncard
    let S : ℝ := (A + A).ncard
    max (k*(k-1)-2*(D-1)) 0 ^ 3 / (9*(k-1)) ≤
      (D-1) * (k*(k+1)/2-S)^2 := by
  classical
  obtain ⟨h1,h2,h3⟩ := cards h
  simp only [h1,h2,h3] at hk ⊢
  exact theorem_one hk

/-- Ruzsa's Conjecture 4.1 with a prescribed witness. -/
theorem ruzsa_2008 :
    ∃ c : ℝ, c = 1/64 ∧ 0 < c ∧ ∀ (H : Type*) [AddCommGroup H] (B : Set H), B.Finite →
      let k : ℝ := B.ncard
      let D : ℝ := (B - B).ncard
      let S : ℝ := (B + B).ncard
      D < c*k^2 → c*k^5 ≤ D*(k*(k+1)/2-S)^2 := by
  classical
  refine ⟨1/64,rfl,by norm_num,?_⟩
  intro H _ B h
  obtain ⟨h1,h2,h3⟩ := cards h
  simp only [h1,h2,h3]
  exact ruzsa_explicit h.toFinset

theorem max_growth [DecidableEq G] {B : Finset G} (ha : B.Nonempty) :
    (B.card : ℝ)^(5/3:ℝ) / 64 ≤ max ((diffs B).card : ℝ) (plus B) := by
  let k := (B.card : ℝ)
  let D := ((diffs B).card : ℝ)
  have hk : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ B.card from Finset.card_pos.mpr ha)
  have hp : 0 ≤ k := by linarith
  have hd : 0 ≤ D := Nat.cast_nonneg _
  by_cases hs : D ≤ k^2/64
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (hd.trans (le_max_left _ _))
    have hpow : (k ^ (5/3:ℝ))^3 = k^5 := by
      rw [← Real.rpow_mul_natCast hp, show (5/3:ℝ) * ↑(3:ℕ) = ↑(5:ℕ) by norm_num,
        Real.rpow_natCast]
    change (k^(5/3:ℝ)/64)^3 ≤ max D (plus B)^3
    rw [div_pow,hpow]
    have hh : 13 * k^5 / 512 ≤ D * plus B^2 := small_D ha hs
    calc
      _ ≤ D * plus B^2 := by linarith [pow_nonneg hp 5]
      _ ≤ max D (plus B) * max D (plus B)^2 :=
        mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (plus_nonneg B) (le_max_right _ _) 2)
          (sq_nonneg _) (hd.trans (le_max_left _ _))
      _ = _ := by ring
  · have h := Real.rpow_le_rpow_of_exponent_le hk (show (5/3:ℝ) ≤ ↑(2:ℕ) by norm_num)
    rw [Real.rpow_natCast] at h
    exact le_trans (div_le_div_of_nonneg_right h (by norm_num)) ((le_of_not_ge hs).trans (le_max_left _ _))

end Ruzsa
