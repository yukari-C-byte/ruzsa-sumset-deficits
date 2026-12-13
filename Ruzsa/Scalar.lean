import Ruzsa.Basic

/-!
The right-endpoint estimates are finite algebraic inequalities. No
integrability assumption or approximation by a numerical quadrature is used.
-/
open Finset Real
namespace Ruzsa

/-- Telescoping a one-step estimate over precisely the deletion layers. -/
theorem layer_sum (k : ℕ) (hk : 1 ≤ k) (P f : ℕ → ℝ)
    (step : ∀ j ∈ Icc 2 k, P j - P (j - 1) ≤ f j) :
    P k - P 1 ≤ ∑ j ∈ Icc 2 k, f j := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have eq : Icc 2 (n + 1) = insert (n + 1) (Icc 2 n) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    rw [eq, sum_insert (by simp)]
    have h₁ := ih (fun j hj => step j (eq.symm ▸ mem_insert_of_mem hj))
    have h₂ := step (n + 1) (by rw [eq]; exact mem_insert_self _ _)
    rw [Nat.add_sub_cancel] at h₂
    linarith

private theorem root_step (a b t : ℝ) (ht : 0 ≤ t) (h : a - b ≤ 2*t) :
    √(max a 0) ^ 3 - √(max b 0) ^ 3 ≤ 3*t * √(max a 0) := by
  have h' : max a 0 - max b 0 ≤ 2*t :=
    sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left b 0])
      (by linarith [le_max_right b 0]))
  let x := √(max a 0)
  let y := √(max b 0)
  have hx : 0 ≤ x := sqrt_nonneg _
  have hy : 0 ≤ y := sqrt_nonneg _
  have hs : x^2 - y^2 ≤ 2*t := by
    dsimp [x,y]
    rwa [sq_sqrt (le_max_right _ _), sq_sqrt (le_max_right _ _)]
  change x^3 - y^3 ≤ 3*t*x
  linarith only [mul_le_mul_of_nonneg_right hs hx,
    mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x + 2*y by linarith)]

private theorem path_bound (k : ℕ) (hk : 1 ≤ k) (u f : ℕ → ℝ) (C : ℝ)
    (h₁ : u 1 ≤ 0)
    (step : ∀ j ∈ Icc 2 k, ∃ t : ℝ, 0 ≤ t ∧ u j - u (j-1) ≤ 2*t ∧
      t * √(max (u j) 0) ≤ C * f j) :
    √(max (u k) 0) ^ 3 ≤ 3 * C * ∑ j ∈ Icc 2 k, f j := by
  have aux := layer_sum k hk (fun j => √(max (u j) 0)^3) (fun j => 3*C*f j)
    (fun j hj => by
      obtain ⟨t,ht,hd,he⟩ := step j hj
      exact (root_step _ _ _ ht hd).trans (by dsimp only; linarith only [he]))
  dsimp only at aux
  rw [← Finset.mul_sum, max_eq_right h₁] at aux
  simpa using aux

private theorem root_prod {t H : ℝ} (ht : 0 ≤ t) (hle : t ≤ H) (x : ℝ) :
    t * √x ≤ √H * √(t*x) := by
  rw [sqrt_mul ht]
  calc
    _ = √t * (√t * √x) := by rw [← mul_assoc, ← sq, sq_sqrt ht]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hle)
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

/-- Theorem 1, passing from the sum of deletion costs to the closed bound. -/
theorem sum_closed (k : ℕ) (hk : 2 ≤ k) (h Δ : ℝ) (hh : 0 ≤ h)
    (hl : (∑ j ∈ Icc 2 k, √(((j : ℝ)-1)*max ((j : ℝ)*(j-1)-2*h) 0)) ≤ √h * Δ) :
    max ((k : ℝ)*(k-1)-2*h) 0 ^ 3 / (9*((k : ℝ)-1)) ≤ h * Δ^2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) - 1 := by linarith
  have aux := path_bound k (by omega) (fun j => (j : ℝ)*(j-1)-2*h)
    (fun j => √(((j : ℝ)-1)*max ((j : ℝ)*(j-1)-2*h) 0))
    (√((k : ℝ) - 1)) (by push_cast; linarith) (fun j hj => by
      obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
      have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj₁
      refine ⟨(j : ℝ)-1, by linarith, ?_, ?_⟩
      · dsimp only
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        linarith
      · exact root_prod (by linarith) (sub_le_sub_right (by exact_mod_cast hj₂) _) _)
  have hs := pow_le_pow_left₀ (pow_nonneg (sqrt_nonneg _) 3)
    (aux.trans (mul_le_mul_of_nonneg_left hl (by positivity))) 2
  rw [← pow_mul, mul_comm 3 2, pow_mul, sq_sqrt (le_max_right _ _),
    mul_pow, mul_pow, mul_pow, sq_sqrt hp.le, sq_sqrt hh] at hs
  apply (div_le_iff₀ (by positivity : 0 < 9 * ((k : ℝ)-1))).mpr
  linarith only [hs]

private theorem closed_fifth (k D Δ u : ℝ) (hk : 2 ≤ k) (hu : 0 ≤ u)
    (hl : u*k^2 ≤ k*(k-1)-2*(D-1))
    (hc : max (k*(k-1)-2*(D-1)) 0 ^ 3 / (9*(k-1)) ≤ (D-1) * Δ^2) :
    u^3/9 * k^5 ≤ D * Δ^2 := by
  have hp : 0 < k := by linarith
  have hp' : 0 < 9*(k-1) := by linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ u*k^2) (hl.trans (le_max_left _ 0)) 3
  calc
    _ = (u*k^2)^3 / (9*k) := by field_simp; ring
    _ ≤ _ := (div_le_div₀ (pow_nonneg (le_max_right _ _) _) hpow hp' (by linarith : 9*(k-1) ≤ 9*k)).trans
      (hc.trans (mul_le_mul_of_nonneg_right (by linarith : D-1 ≤ D) (sq_nonneg Δ)))

/-- The numerical implication (3) in the paper. -/
theorem small_closed (k : ℕ) (hk : 2 ≤ k) (D Δ : ℝ) (hD : k ≤ D)
    (hs : D ≤ (k : ℝ)^2 / 64)
    (hc : max ((k : ℝ)*(k-1)-2*(D-1)) 0 ^ 3 / (9*((k : ℝ)-1)) ≤ (D-1) * Δ^2) :
    13 * (k : ℝ)^5 / 512 ≤ D * Δ^2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h := closed_fifth k D Δ (61/64) hk' (by norm_num) (by linarith) hc
  linarith only [h, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 5]

/-- An explicit choice uniform for each fixed threshold below one half.
The small-size case uses the integrality gap supplied by the combinatorial argument. -/
theorem theta_closed (k : ℕ) (hk : 2 ≤ k) (D Δ θ : ℝ) (ht : θ < 1/2)
    (hD : k ≤ D) (hΔ : 1 ≤ Δ) (hs : D ≤ θ * (k : ℝ)^2)
    (hc : max ((k : ℝ)*(k-1)-2*(D-1)) 0 ^ 3 / (9*((k : ℝ)-1)) ≤ (D-1) * Δ^2) :
    min ((1/2-θ)^3 / 9) ((1/2-θ)^4) * (k : ℝ)^5 ≤ D * Δ^2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  have hu : 0 ≤ 1/2 - θ := by linarith
  by_cases hl : 1 ≤ (1/2-θ)*k
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (closed_fifth k D Δ (1/2-θ) hk' hu
        (by linarith [mul_le_mul_of_nonneg_right hl hp.le]) hc)
  · calc
      _ ≤ (1/2-θ)^4 * (k : ℝ)^5 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (k : ℝ) * ((1/2-θ) * k)^4 := by ring
      _ ≤ D * Δ^2 := by
        have h₁ := pow_le_pow_left₀ (mul_nonneg hu hp.le) (le_of_not_ge hl) 4
        have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hΔ 2
        exact mul_le_mul hD (by linarith only [h₁,h₂]) (by positivity) (hp.le.trans hD)

private theorem paid_root {S j : ℝ} (hS : 0 < S) :
    √(j * max (j^2-2*S) 0) ≤ √S * √(max (j^3 / S - 2*j) 0) := by
  rw [← sqrt_mul hS.le]
  apply sqrt_le_sqrt
  rcases le_total (j^2 - 2*S) 0 with h|h
  · rw [max_eq_right h, mul_zero]
    exact mul_nonneg hS.le (le_max_right _ _)
  · rw [max_eq_left h]
    calc
      _ = S * (j^3 / S - 2*j) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hS.le

/-- The companion estimate following Theorem 4. -/
theorem diff_closed (k : ℕ) (hk : 1 ≤ k) (S Δ : ℝ) (hS : 1 ≤ S)
    (hl : (∑ j ∈ Icc 2 k, 2 * √(max ((j : ℝ)^3 / S - 2 * j) 0)) ≤ Δ) :
    4 * max ((k : ℝ)^2 - 2*S) 0 ^ 3 / (9*(k : ℝ)) ≤ S * Δ^2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  have hS' : 0 < S := by linarith
  have aux := path_bound k hk (fun j => (j : ℝ)^2-2*S)
    (fun j => √S * √(max ((j : ℝ)^3/S-2*j) 0))
    (√(k : ℝ)) (by push_cast; linarith) (fun j hj => by
      obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
      have hj' : 0 ≤ (j : ℝ) := by positivity
      refine ⟨j, hj', ?_, ?_⟩
      · dsimp only
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        linarith
      · exact (root_prod hj' (by exact_mod_cast hj₂ : (j : ℝ) ≤ k) _).trans
          (mul_le_mul_of_nonneg_left (paid_root hS') (sqrt_nonneg _)))
  rw [← Finset.mul_sum] at aux hl
  have h : 2 * √(max ((k : ℝ)^2 - 2*S) 0)^3 ≤ 3*√(k : ℝ) * √S * Δ := by
    linarith only [aux, mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ 3 * √(k : ℝ) * √S)]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, sq_sqrt (le_max_right _ _),
    mul_pow, mul_pow, mul_pow, sq_sqrt hp.le, sq_sqrt hS'.le] at hs
  apply (div_le_iff₀ (by positivity : 0 < 9 * (k : ℝ))).mpr
  linarith only [hs]

end Ruzsa

