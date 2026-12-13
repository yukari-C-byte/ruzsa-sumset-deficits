import Ruzsa.Deletion
import Ruzsa.Energy

noncomputable section
open Finset
namespace Ruzsa
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

theorem sidon (ha : A.Nonempty) (hz : plus A = 0) : minus A = 0 := by
  have unique : ∀ d ∈ (diffs A).erase 0, r A d = 1 := by
    intro d hd
    obtain ⟨hd0,h⟩ := mem_erase.mp hd
    obtain ⟨a,ha',x,hx,rfl⟩ := mem_diffs.mp h
    have hax : a ≠ x := sub_ne_zero.mp hd0
    apply card_eq_one.mpr
    refine ⟨x, ?_⟩
    ext y
    rw [mem_singleton, mem_filter]
    constructor
    · rintro ⟨hy,ht⟩
      by_contra hyx
      have hp : y + (a-x) ∈ N A x := by
        apply mem_filter.mpr
        refine ⟨ht,mem_sums.mpr ⟨y,mem_erase.mpr ⟨hyx,hy⟩,a,mem_erase.mpr ⟨hax,ha'⟩,?_⟩⟩
        rw [add_left_comm, add_sub_cancel]
      have hq : (0:ℝ) < q A x := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hp⟩)
      linarith [plus_step hx,plus_nonneg (A.erase x)]
    · rintro rfl
      exact ⟨hx,by simpa using ha'⟩
  have h := r_off ha
  rw [sum_congr rfl (fun d hd => congrArg Nat.cast (unique d hd)),sum_const] at h
  simp only [Nat.cast_one,nsmul_eq_mul,mul_one] at h
  have he : (((diffs A).erase 0).card : ℝ) + 1 = (diffs A).card := by
    exact_mod_cast card_erase_add_one (zero_mem ha)
  unfold minus
  linarith

theorem plus_ge_one (ha : A.Nonempty) (hd : ((diffs A).card : ℝ) < (A.card : ℝ)^2/2) :
    1 ≤ plus A := by
  obtain ⟨n,hn⟩ := plus_integral A
  have hp : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hn
    have hh := sidon ha hn
    unfold minus at hh
    nlinarith [sq_nonneg ((A.card : ℝ)-1)]
  rw [hn]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hp)

end Ruzsa
