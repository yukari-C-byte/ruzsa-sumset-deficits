import Ruzsa.Energy

noncomputable section
open Finset
namespace Ruzsa
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}

theorem support_S (ha : A.Nonempty) : 1 ≤ (sums A).card := by
  obtain ⟨a,h⟩ := ha
  exact card_pos.mpr ⟨_,mem_sums.mpr ⟨a,h,a,h,rfl⟩⟩

theorem energy_S (ha : A.Nonempty) : EnergyBound A (sums A).card := by
  have hp : (0:ℝ) < (sums A).card := by exact_mod_cast (support_S ha : 0 < _)
  refine ⟨hp,fun B hs _ => (div_le_iff₀ hp).mpr ?_⟩
  have h := image_bound (B ×ˢ B) (fun p => p.1 + p.2)
  rw [← energy_quad, card_product] at h
  push_cast at h
  rw [show (B.card : ℝ)^4 = ((B.card : ℝ)*B.card)^2 by ring, mul_comm (energy B)]
  exact le_trans h (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (sums_mono hs))) (energy_nonneg _))

theorem energy_D (ha : A.Nonempty) : EnergyBound A (diffs A).card := by
  have hp : (0:ℝ) < (diffs A).card := Nat.cast_pos.mpr (card_pos.mpr ⟨0,zero_mem ha⟩)
  refine ⟨hp,fun B hs _ => (div_le_iff₀ hp).mpr ?_⟩
  have h := cauchy (diffs B) (fun d => (r B d : ℝ))
  rw [r_total, ← pow_mul] at h
  rw [mul_comm (energy B)]
  exact le_trans h (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (diffs_mono hs))) (energy_nonneg _))

theorem energy_min (ha : A.Nonempty) :
    EnergyBound A (min ((sums A).card : ℝ) ((diffs A).card : ℝ)) := by
  cases min_choice ((sums A).card : ℝ) ((diffs A).card : ℝ) with
  | inl h => rw [h]; exact energy_S ha
  | inr h => rw [h]; exact energy_D ha

theorem energy_nonzero (hs : B ⊆ A) (hb : B.Nonempty) :
    ((B.card : ℝ)*(B.card-1))^2 ≤
      ((diffs A).card - (1:ℝ)) * (energy B - (B.card : ℝ)^2) := by
  have h := cauchy ((diffs B).erase 0) (fun d => (r B d : ℝ))
  rw [r_off hb, energy_off hb] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have hc := card_erase_add_one (zero_mem hb)
    have hh : (((diffs B).erase 0).card : ℝ) + 1 ≤ (diffs A).card := by
      exact_mod_cast hc.le.trans (card_le_card (diffs_mono hs))
    linarith
  · rw [← energy_off hb]
    exact sum_nonneg fun _ _ => sq_nonneg _

end Ruzsa
