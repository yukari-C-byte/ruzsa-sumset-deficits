import Ruzsa.Deletion
import Ruzsa.Difference
import Ruzsa.Support
import Mathlib.Data.Int.Interval

/-! The whole-set energy example. A sufficiently distant positive point
contributes nothing to either deficit. -/
noncomputable section
namespace Ruzsa
open Finset

theorem large_insert {C : Finset ℤ} (hC : C.Nonempty) {x : ℤ}
    (h : ∀ a ∈ C, 0 < a ∧ 3 * a < x) :
    plus (insert x C) = plus C ∧ minus (insert x C) = minus C := by
  have hx : x ∉ C := fun hx => by have := h x hx; omega
  have hn : N (insert x C) x = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨hv, hs⟩ := mem_filter.mp hv
    rw [erase_insert hx] at hs
    obtain ⟨a, ha, b, hb, he⟩ := mem_sums.mp hs
    have := h a ha
    have := h b hb
    rcases mem_insert.mp hv with e | hv'
    · omega
    · have := h v hv'
      omega
  have hi : retained C x = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨hu, hd⟩ := mem_inter.mp hd
    obtain ⟨u, huC, rfl⟩ := mem_image.mp hu
    obtain ⟨a, ha, b, hb, he⟩ := mem_diffs.mp hd
    have := h u huC
    have := h a ha
    have := h b hb
    omega
  have ht : overlap C x = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨hu, hv⟩ := mem_inter.mp (mem_sdiff.mp hd).1
    obtain ⟨u, huC, rfl⟩ := mem_image.mp hu
    obtain ⟨v, hv, he⟩ := mem_image.mp hv
    have := h u huC
    have := h v hv
    omega
  have hj : 2 ≤ (insert x C).card := by
    rw [card_insert_of_not_mem hx]
    have := card_pos.mpr hC
    omega
  have hp := plus_step (mem_insert_self x C)
  have hm := diff_exact (mem_insert_self x C) hj
  simp only [erase_insert hx, q, hn, hi, ht, card_empty, Nat.cast_zero, mul_zero, add_zero,
    sub_eq_zero] at hp hm
  exact ⟨hp, hm⟩

/-- Insert four times the current maximum until the cardinality is k. -/
theorem interval_extend (m k : ℕ) (hm : 1 ≤ m) (hk : m ≤ k) :
    ∃ A : Finset ℤ, A.card = k ∧ Icc (1 : ℤ) (m : ℤ) ⊆ A ∧
      plus A = plus (Icc (1 : ℤ) (m : ℤ)) ∧ minus A = minus (Icc (1 : ℤ) (m : ℤ)) := by
  let J := Icc (1 : ℤ) (m : ℤ)
  suffices ∃ A : Finset ℤ, A.card = k ∧ J ⊆ A ∧ plus A = plus J ∧
      minus A = minus J ∧ ∀ a ∈ A, 0 < a by
    obtain ⟨A, ha, hs, hp, hd, _⟩ := this
    exact ⟨A, ha, hs, hp, hd⟩
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨J, by simp [J, Int.card_Icc], Subset.refl _, rfl, rfl, ?_⟩
    exact fun _ ha => (mem_Icc.mp ha).1
  | succ k hk ih =>
    obtain ⟨A, ha, hs, hp, hd, hpos⟩ := ih
    have hA : A.Nonempty := card_pos.mp (by omega)
    let x := 4 * A.max' hA
    have hx : 0 < x := by
      have := hpos _ (max'_mem A hA)
      unfold x
      omega
    have h : ∀ a ∈ A, 0 < a ∧ 3*a < x := by
      intro a h
      have := le_max' A a h
      have := hpos a h
      unfold x
      omega
    have hnot : x ∉ A := fun h' => by have := h x h'; omega
    obtain ⟨e, f⟩ := large_insert hA h
    refine ⟨insert x A, by rw [card_insert_of_not_mem hnot, ha], hs.trans (subset_insert ..),
      e.trans hp, f.trans hd, ?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact hx
    · exact hpos _ h

theorem energy_mono {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}
    (hs : B ⊆ A) : energy B ≤ energy A := by
  have hr (d : G) : r B d ≤ r A d := by
    apply card_le_card
    intro w hw
    obtain ⟨hw, ht⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hs hw, hs ht⟩
  exact (sum_le_sum (s := diffs B) (fun d _ => pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (hr d) : (r B d : ℝ) ≤ r A d) 2)).trans
    (sum_le_sum_of_subset_of_nonneg (diffs_mono hs) (fun _ _ _ => sq_nonneg _))

theorem interval_energy {m : ℕ} (hm : 1 ≤ m) {A : Finset ℤ}
    (hs : Icc (1 : ℤ) (m : ℤ) ⊆ A) : (m : ℝ)^4 / (2*m - 1) ≤ energy A := by
  let J := Icc (1 : ℤ) (m : ℤ)
  have hJ : J.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hj : J.card = m := by simp [J, Int.card_Icc]
  have ht : sums J ⊆ Icc (2 : ℤ) (2 * (m : ℤ)) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sums.mp hz
    have := mem_Icc.mp ha
    have := mem_Icc.mp hb
    exact mem_Icc.mpr (by omega)
  have hu : ((sums J).card : ℝ) ≤ 2*m - 1 := by
    have h := card_le_card ht
    rw [Int.card_Icc] at h
    have h' : (sums J).card + 1 ≤ 2*m := by omega
    rw [le_sub_iff_add_le]
    exact_mod_cast h'
  obtain ⟨hS, he⟩ := energy_S hJ
  have he' := he J (Subset.refl _) hJ
  rw [hj] at he'
  exact (div_le_div_of_nonneg_left (by positivity) hS hu).trans
    (he'.trans (energy_mono hs))

theorem interval_family (m k : ℕ) (hm : 1 ≤ m) (hk : m ≤ k) :
    ∃ A : Finset ℤ, A.card = k ∧ plus A + minus A ≤ 2 * (m : ℝ)^2 ∧
      (m : ℝ)^3 ≤ 2 * energy A ∧ Icc (1 : ℤ) (m : ℤ) ⊆ A ∧
      plus A = plus (Icc (1 : ℤ) (m : ℤ)) ∧ minus A = minus (Icc (1 : ℤ) (m : ℤ)) := by
  obtain ⟨A, ha, hs, hp, hd⟩ := interval_extend m k hm hk
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨A, ha, ?_, ?_, hs, hp, hd⟩
  · rw [hp, hd]
    let J := Icc (1 : ℤ) (m : ℤ)
    have hj : J.card = m := by simp [J, Int.card_Icc]
    change plus J + minus J ≤ _
    unfold plus minus
    rw [hj]
    nlinarith [Nat.cast_nonneg (α := ℝ) (sums J).card, Nat.cast_nonneg (α := ℝ) (diffs J).card]
  · have h := (div_le_iff₀ (show (0 : ℝ) < 2*m - 1 by linarith)).mp (interval_energy hm hs)
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by linarith)
    nlinarith [energy_nonneg A]

end Ruzsa


