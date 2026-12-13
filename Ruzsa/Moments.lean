import Ruzsa.Links
import Ruzsa.Support

open Finset
noncomputable section
namespace Ruzsa
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}

theorem links_lower (hb : B.Nonempty) :
    energy B - 3*(B.card : ℝ)^2 + 2*B.card ≤
      ∑ d ∈ (diffs B).erase 0, (r B d : ℝ) * max ((r B d : ℝ)-2) 0 := by
  calc
    _ = ∑ d ∈ (diffs B).erase 0, ((r B d : ℝ)^2 - 2*r B d) := by
      rw [sum_sub_distrib,← mul_sum,energy_off hb,r_off hb]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun d _ => ?_
      have h := mul_le_mul_of_nonneg_left (le_max_left ((r B d : ℝ)-2) 0)
        (Nat.cast_nonneg (r B d))
      linarith

theorem links_energy (hb : B.Nonempty) :
    energy B - 3*(B.card : ℝ)^2 + 2*B.card ≤
      ∑ x ∈ B, (q B x : ℝ)*((q B x : ℝ)-1) := (links_lower hb).trans (links_square B)

theorem choose_plus (hb : B.Nonempty) :
    ∃ x ∈ B, energy B - 3*(B.card : ℝ)^2 + 2*B.card ≤ (B.card : ℝ)*(q B x : ℝ)^2 := by
  obtain ⟨x,hx,hm⟩ := exists_max_image B (fun y => (q B y : ℝ)^2) hb
  refine ⟨x,hx,(links_energy hb).trans ?_⟩
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun y hy => le_trans ?_ (hm y hy)
  dsimp
  linarith [Nat.cast_nonneg (α := ℝ) (q B y)]

theorem choose_triples (hb : B.Nonempty) :
    ∃ x ∈ B, energy B ≤ (B.card : ℝ)*triples B x := by
  obtain ⟨x,hx,hm⟩ := exists_max_image B (fun y => (triples B y : ℝ)) hb
  refine ⟨x,hx,?_⟩
  rw [energy_triples, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hm

theorem nonzero_step (hs : B ⊆ A) (hj : 2 ≤ B.card) :
    ∃ x ∈ B, ((B.card : ℝ)-1) *
      max ((B.card : ℝ)*(B.card-1)-2*((diffs A).card-1:ℝ)) 0 ≤
      ((diffs A).card - (1:ℝ))*(q B x : ℝ)^2 := by
  have hb := card_pos.mp (show 0 < B.card by omega)
  have hk := size_le_D (hb.mono hs)
  have hd : (0:ℝ) ≤ (diffs A).card - (1:ℝ) := by
    have h : (1:ℝ) ≤ (diffs A).card := by
      exact_mod_cast (show 1 ≤ B.card from card_pos.mpr hb).trans ((card_le_card hs).trans hk)
    linarith
  have hp : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hb)
  obtain ⟨x,hx,h⟩ := choose_plus hb
  refine ⟨x,hx,?_⟩
  rcases max_choice ((B.card : ℝ)*(B.card-1)-2*((diffs A).card-1:ℝ)) 0 with he|he
  · rw [he]
    apply le_of_mul_le_mul_left _ hp
    linarith only [energy_nonzero hs hb, mul_le_mul_of_nonneg_left h hd]
  · rw [he, mul_zero]
    exact mul_nonneg hd (sq_nonneg _)

end Ruzsa
