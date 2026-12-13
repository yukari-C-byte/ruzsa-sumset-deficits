import Ruzsa.Counting

open Finset
noncomputable section
namespace Ruzsa
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem plus_step {B : Finset G} {x : G} (hx : x ∈ B) :
    plus B - plus (B.erase x) = q B x := by
  let U := B.image (x + ·)
  let H := sums (B.erase x)
  have hU : U.card = B.card := card_image_of_injective _ (fun _ _ => add_left_cancel)
  have hu : U ∪ H = sums B := by
    ext z
    rw [mem_union, mem_sums (A := B)]
    constructor
    · rintro (h|h)
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact ⟨x,hx,v,hv,rfl⟩
      · obtain ⟨a,ha,b,hb,rfl⟩ := mem_sums.mp h
        exact ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,rfl⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      by_cases ha' : a = x
      · subst a
        exact .inl (mem_image_of_mem _ hb)
      by_cases hb' : b = x
      · subst b
        exact .inl (mem_image.mpr ⟨a,ha,add_comm _ _⟩)
      exact .inr (mem_sums.mpr ⟨a,mem_erase.mpr ⟨ha',ha⟩,b,mem_erase.mpr ⟨hb',hb⟩,rfl⟩)
  have hi : U ∩ H = (N B x).image (x + ·) := by
    rw [show U ∩ H = U.filter (· ∈ H) by ext; simp]
    exact filter_image
  have h := card_union_add_card_inter U H
  rw [hu, hi, hU, card_image_of_injective _ (fun _ _ => add_left_cancel)] at h
  have he : ((B.erase x).card : ℝ) + 1 = B.card := by
    exact_mod_cast card_erase_add_one hx
  have hc : ((sums B).card : ℝ) + q B x = B.card + (sums (B.erase x)).card := by
    exact_mod_cast h
  unfold plus
  rw [show ((B.erase x).card : ℝ) = B.card - 1 by linarith]
  linarith

theorem plus_singleton (x : G) : plus {x} = 0 := by
  simp [plus, sums]
theorem minus_singleton (x : G) : minus {x} = 0 := by
  simp [minus, diffs]

theorem plus_integral (B : Finset G) : ∃ n : ℕ, plus B = n := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp [plus, sums]⟩
  | @insert x B hx ih =>
    obtain ⟨n,hn⟩ := ih
    have h := plus_step (mem_insert_self x B)
    rw [erase_insert hx, hn] at h
    exact ⟨q (insert x B) x + n, by push_cast; linarith⟩

theorem plus_nonneg (B : Finset G) : 0 ≤ plus B := by
  obtain ⟨n,hn⟩ := plus_integral B
  rw [hn]
  positivity

omit [AddCommGroup G] in
/-- Telescope along a chain, choosing a fresh vertex at each stage. -/
theorem layers {A : Finset G} (hA : A.Nonempty) (F : Finset G → ℝ) (g : ℕ → ℝ)
    (base : ∀ x, F {x} = 0)
    (step : ∀ B ⊆ A, 2 ≤ B.card → ∃ x ∈ B, g B.card ≤ F B - F (B.erase x)) :
    ∑ j ∈ Icc 2 A.card, g j ≤ F A := by
  suffices ∀ B ⊆ A, B.Nonempty → ∑ j ∈ Icc 2 B.card, g j ≤ F B from
    this A (Subset.refl A) hA
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro hs hn
    have hp := card_pos.mpr hn
    by_cases h : B.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h
      rw [base, card_singleton, Icc_eq_empty_of_lt (by decide : 1 < (2:ℕ)), sum_empty]
    have hj : 2 ≤ B.card := by omega
    obtain ⟨x,hx,hl⟩ := step B hs hj
    have he := card_erase_add_one hx
    have hh := ih (B.erase x) (erase_ssubset hx) (Subset.trans (erase_subset _ _) hs)
      (card_pos.mp (by omega))
    have hi : Icc 2 B.card = insert B.card (Icc 2 (B.erase x).card) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hi, sum_insert (by rw [mem_Icc]; omega)]
    linarith

end Ruzsa
