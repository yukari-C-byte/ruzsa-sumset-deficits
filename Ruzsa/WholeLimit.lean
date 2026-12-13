import Ruzsa.Whole
import Ruzsa.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The interval and distant points example, indexed by k = n + 1. -/
open Filter Topology Real Finset Asymptotics
noncomputable section
namespace Ruzsa

noncomputable def seed (k : ℕ) := ⌊(k : ℝ)^(3/4:ℝ)⌋₊

private theorem seed_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ seed k ∧ seed k ≤ k ∧
    (seed k : ℝ) ≤ (k : ℝ)^(3/4:ℝ) ∧ (k : ℝ)^(3/4:ℝ) ≤ 2*seed k := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 1 ≤ seed k := Nat.floor_pos.mpr (Real.one_le_rpow h (by norm_num))
  have h₂ : (seed k : ℝ) ≤ (k : ℝ)^(3/4:ℝ) := Nat.floor_le (by positivity)
  refine ⟨h₁,Nat.cast_le (α := ℝ) |>.mp (h₂.trans ?_),h₂,?_⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (3/4:ℝ) ≤ 1)
  · have hm : 1 ≤ (seed k : ℝ) := by exact_mod_cast h₁
    have he : (k : ℝ)^(3/4:ℝ) < (seed k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith

noncomputable def wholeA (n : ℕ) : Finset ℤ :=
  let h := seed_bounds (Nat.succ_pos n)
  (interval_family _ _ h.1 h.2.1).choose

noncomputable def wholeV (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)^4 / energy (wholeA n)

theorem whole_spec (n : ℕ) :
    let A := wholeA n
    let m := seed (n+1)
    let I := Icc (1:ℤ) (m:ℤ)
    A.card = n+1 ∧ plus A + minus A ≤ 2*(m:ℝ)^2 ∧
      (m:ℝ)^3 ≤ 2 * energy A ∧ I ⊆ A ∧ plus A = plus I ∧ minus A = minus I := by
  have h := seed_bounds (Nat.succ_pos n)
  exact (interval_family _ _ h.1 h.2.1).choose_spec

theorem whole_pos (n : ℕ) :
    (wholeA n).Nonempty ∧ 0 < energy (wholeA n) ∧ 0 < wholeV n ∧
    ((wholeA n).card : ℝ)^4 / wholeV n = energy (wholeA n) := by
  have he : 0 < energy (wholeA n) := by
    have hm : (0:ℝ) < seed (n+1) := Nat.cast_pos.mpr (seed_bounds (Nat.succ_pos n)).1
    linarith only [pow_pos hm 3,(whole_spec n).2.2.1]
  refine ⟨card_pos.mp (by rw [(whole_spec n).1]; omega),he,?_,?_⟩
  · unfold wholeV
    positivity
  · rw [(whole_spec n).1,wholeV]
    field_simp

theorem minus_nonneg {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (ha : A.Nonempty) : 0 ≤ minus A :=
  (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sqrt_nonneg _)).trans
    (unrounded ha (energy_D ha)).2

private theorem ratio_sq (k m p E : ℝ) (hk : 0 < k) (hm : 0 < m)
    (hp : 0 ≤ p) (hu : p ≤ 2*m^2) (he : m^3 ≤ 2*E) :
    (p * √(k^4/E) / k^(5/2:ℝ))^2 ≤ 8*m/k := by
  have hE : 0 < E := by linarith [pow_pos hm 3]
  rw [div_pow, mul_pow, sq_sqrt (by positivity : 0 ≤ k^4/E), ← Real.rpow_mul_natCast hk.le,
    show (5/2:ℝ) * ↑(2:ℕ) = ↑(5:ℕ) by norm_num, Real.rpow_natCast]
  have h : p^2 ≤ 8*m*E := by
    linarith only [pow_le_pow_left₀ hp hu 2,mul_le_mul_of_nonneg_left he hm.le]
  rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) hk]
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hk.le 5)]

private theorem volume (k m E : ℝ) (hk : 0 < k) (hm : k^(3/4:ℝ) ≤ 2*m)
    (hE : 0 < E) (he : m^3 ≤ 2*E) :
    k^4/E/k^2 ≤ 16 * k^(-(1/4:ℝ)) := by
  have h : k^2 * k^(1/4:ℝ) ≤ 16 * E := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hk,
       show (↑(2:ℕ) + 1/4:ℝ) = (3/4:ℝ) * ↑(3:ℕ) by norm_num, Real.rpow_mul_natCast hk.le]
    linarith only [pow_le_pow_left₀ (by positivity) hm 3,he]
  rw [Real.rpow_neg hk.le]
  rw [← div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg k)]

private theorem quarter :
    Tendsto (fun n : ℕ => ((↑(n+1 : ℕ)) : ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem whole_small : wholeV =o[atTop] fun n => ((↑(n+1 : ℕ)) : ℝ)^2 := by
  rw [isLittleO_iff_tendsto (by intro n h; exfalso; exact (by positivity : 0 < ((↑(n+1 : ℕ)) : ℝ)^2).ne' h)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => 16 * ((↑(n+1 : ℕ)) : ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) by
      simpa using quarter.const_mul 16)
  · exact fun n => div_nonneg (whole_pos n).2.2.1.le (sq_nonneg _)
  · exact fun n => volume _ _ _ (by positivity) (seed_bounds (Nat.succ_pos n)).2.2.2
      (whole_pos n).2.1 (whole_spec n).2.2.1

noncomputable def totalRatio (n : ℕ) : ℝ :=
  (plus (wholeA n) + minus (wholeA n)) * √(wholeV n) / ((↑(n+1 : ℕ)) : ℝ)^(5/2:ℝ)

theorem total_bound (n : ℕ) :
    0 ≤ totalRatio n ∧ totalRatio n ≤ 3 * √((seed (n+1):ℝ) / ((↑(n+1 : ℕ)) : ℝ)) := by
  have hp := add_nonneg (plus_nonneg (wholeA n)) (minus_nonneg (whole_pos n).1)
  have hs := whole_spec n
  have hm : (0:ℝ) < seed (n+1) := Nat.cast_pos.mpr (seed_bounds (Nat.succ_pos n)).1
  constructor
  · unfold totalRatio
    positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  refine (ratio_sq _ _ _ _ (by positivity) hm hp hs.2.1 hs.2.2.1).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem whole_order :
    totalRatio =O[atTop] fun n => √((seed (n+1):ℝ) / ((↑(n+1 : ℕ)) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 3
  refine Eventually.of_forall fun n => ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (total_bound n).1,abs_of_nonneg (sqrt_nonneg _)]
  exact (total_bound n).2

theorem whole_limit : Tendsto totalRatio atTop (𝓝 0) := by
  have hseed : Tendsto (fun n : ℕ => (seed (n+1):ℝ) / ((↑(n+1 : ℕ)) : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds quarter
    · intro n
      dsimp
      positivity
    · intro n
      dsimp
      rw [div_le_iff₀ (by positivity), ← Real.rpow_add_one (by positivity : ((↑(n+1 : ℕ)) : ℝ) ≠ 0),
        show -(1/4:ℝ)+1=3/4 by norm_num]
      exact (seed_bounds (Nat.succ_pos n)).2.2.1
  exact whole_order.trans_tendsto (by simpa using hseed.sqrt)

theorem whole_failure :
    ∀ᶠ n in atTop,
      plus (wholeA n) < (∑ j ∈ Icc 2 (n+1), √(max ((j : ℝ)^3/wholeV n - 3*j + 2) 0)) ∧
      minus (wholeA n) < (∑ j ∈ Icc 2 (n+1), 2 * √(max ((j : ℝ)^3/wholeV n - 2*j) 0)) :=
  layer_failure (k := fun n => n+1) (V := wholeV)
    (p := fun n => plus (wholeA n)) (m := fun n => minus (wholeA n))
    (tendsto_add_atTop_nat 1) whole_small (fun n => (whole_pos n).2.2.1)
    (fun _ => plus_nonneg _) (fun n => minus_nonneg (whole_pos n).1) whole_limit

end Ruzsa
