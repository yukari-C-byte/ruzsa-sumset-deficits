import Ruzsa.Counting

noncomputable section
open Finset
namespace Ruzsa

theorem cauchy {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x)^2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

section
variable {α β : Type*} [DecidableEq β]
theorem fiber_mass (s : Finset α) (f : α → β) (g : β → ℝ) :
    ∑ y ∈ s.image f, (((s.filter fun a => f a = y).card : ℝ) * g y) = ∑ a ∈ s, g (f a) := by
  simpa only [sum_const, nsmul_eq_mul] using
    sum_fiberwise_of_maps_to' (s := s) (t := s.image f) (g := f)
      (fun _ => mem_image_of_mem f) g

theorem fiber_sq (s : Finset α) (f : α → β) :
    ∑ y ∈ s.image f, ((s.filter fun a => f a = y).card : ℝ)^2 =
      ∑ a ∈ s, ∑ b ∈ s, (if f b = f a then (1:ℝ) else 0) := by
  simp_rw [sq, sum_boole]
  exact fiber_mass s f (fun y => ((s.filter fun a => f a = y).card : ℝ))

theorem image_bound (s : Finset α) (f : α → β) :
    (s.card : ℝ)^2 ≤ ((s.image f).card : ℝ) *
      ∑ a ∈ s, ∑ b ∈ s, (if f b = f a then (1:ℝ) else 0) := by
  have hm : (∑ y ∈ s.image f, ((s.filter fun a => f a = y).card : ℝ)) = s.card := by
    simpa using fiber_mass s f (fun _ => 1)
  rw [← fiber_sq, ← hm]
  exact cauchy _ _
end

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem energy_triples (B : Finset G) : energy B = ∑ x ∈ B, (triples B x : ℝ) := by
  unfold energy
  simp_rw [sq]
  rw [sum_r_mul B (fun d => (r B d : ℝ))]
  apply sum_congr rfl
  intro x _
  rw [triples, ← sum_boole, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [r, ← sum_boole]
  refine sum_congr rfl fun b _ => ?_
  dsimp
  rw [← add_sub_assoc, add_comm b a]

/-- The literal count of ordered solutions x+c=a+b, with all four entries in B. -/
theorem energy_quad (B : Finset G) :
    energy B = ∑ p ∈ B ×ˢ B, ∑ t ∈ B ×ˢ B,
      (if t.1 + t.2 = p.1 + p.2 then (1:ℝ) else 0) := by
  rw [energy_triples, sum_product]
  apply sum_congr rfl
  intro x _
  rw [sum_comm, triples, ← sum_boole]
  apply sum_congr rfl
  intro t _
  simp_rw [← sub_eq_iff_eq_add', sum_ite_eq]

theorem energy_sums (B : Finset G) :
    energy B = ∑ y ∈ sums B, (((B ×ˢ B).filter fun p => p.1 + p.2 = y).card : ℝ)^2 := by
  rw [energy_quad]
  exact (fiber_sq _ (fun p : G × G => p.1 + p.2)).symm

theorem energy_nonneg (B : Finset G) : 0 ≤ energy B :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem zero_mem {B : Finset G} (hb : B.Nonempty) : 0 ∈ diffs B := by
  obtain ⟨x,hx⟩ := hb
  exact mem_diffs.mpr ⟨x,hx,x,hx,sub_self _⟩

theorem size_le_D {A : Finset G} (ha : A.Nonempty) : A.card ≤ (diffs A).card := by
  obtain ⟨x,hx⟩ := ha
  exact card_le_card_of_injOn (· - x) (fun y hy => mem_diffs.mpr ⟨y,hy,x,hx,rfl⟩)
    sub_left_injective.injOn

theorem r_zero (B : Finset G) : r B 0 = B.card := by
  unfold r
  rw [filter_true_of_mem (by intro w hw; simpa using hw)]
theorem r_total (B : Finset G) : ∑ d ∈ diffs B, (r B d : ℝ) = (B.card : ℝ)^2 := by
  simpa [sq] using sum_r_mul B (fun _ => 1)

theorem r_off {B : Finset G} (hb : B.Nonempty) :
    ∑ d ∈ (diffs B).erase 0, (r B d : ℝ) = (B.card : ℝ)*(B.card-1) := by
  have h := sum_erase_add (diffs B) (fun d => (r B d : ℝ)) (zero_mem hb)
  simp only [r_zero, r_total] at h
  linarith

theorem energy_off {B : Finset G} (hb : B.Nonempty) :
    ∑ d ∈ (diffs B).erase 0, (r B d : ℝ)^2 = energy B - (B.card : ℝ)^2 := by
  apply eq_sub_iff_add_eq.mpr
  simpa only [r_zero] using sum_erase_add (diffs B) (fun d => (r B d : ℝ)^2) (zero_mem hb)

theorem diffs_mono {B A : Finset G} (hs : B ⊆ A) : diffs B ⊆ diffs A :=
  image_mono _ (product_subset_product hs hs)
theorem sums_mono {B A : Finset G} (hs : B ⊆ A) : sums B ⊆ sums A :=
  image_mono _ (product_subset_product hs hs)

end Ruzsa
