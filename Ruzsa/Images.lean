import Ruzsa.Energy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Sums of images, for two injective homomorphisms on a Cartesian power. -/
noncomputable section
namespace Ruzsa
open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

/-- All outputs P(u) + Q(v), with u and v chosen independently. -/
noncomputable def joint (P Q : G →+ H) (X : Finset G) : Finset H :=
  (X ×ˢ X).image fun p => P p.1 + Q p.2

theorem joint_collisions (P Q : G →+ H) (X : Finset G) :
    (∑ p ∈ X ×ˢ X, ∑ t ∈ X ×ˢ X,
        if P t.1 + Q t.2 = P p.1 + Q p.2 then (1 : ℝ) else 0) =
      ∑ d ∈ diffs X, (r X d : ℝ) * ∑ e ∈ diffs X,
        (r X e : ℝ) * (if P d = -Q e then (1 : ℝ) else 0) := by
  simp_rw [sum_product]
  rw [sum_r_mul X (fun d => ∑ e ∈ diffs X,
    (r X e : ℝ) * (if P d = -Q e then (1 : ℝ) else 0))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_r_mul X (fun e => if P (y - x) = -Q e then (1 : ℝ) else 0)]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  dsimp
  simp only [map_sub, neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (Q u) (P x)]

private theorem one_match {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (hp : ∀ a b, p a → p b → a = b) (z : ℝ) (hz : 0 ≤ z) :
    (∑ a ∈ s, if p a then z else 0) ≤ z := by
  by_cases h : ∃ a ∈ s, p a
  · obtain ⟨a, ha, hpa⟩ := h
    rw [sum_eq_single_of_mem a ha (fun b _ hne =>
        if_neg (fun hpb => hne (hp b a hpb hpa))), if_pos hpa]
  · push_neg at h
    rw [sum_eq_zero (fun a ha => if_neg (h a ha))]
    exact hz

private theorem matched_le (P Q : G →+ H) (hP : Function.Injective P)
    (hQ : Function.Injective Q) (X : Finset G) :
    (∑ d ∈ diffs X, (r X d : ℝ) * ∑ e ∈ diffs X,
        (r X e : ℝ) * (if P d = -Q e then (1 : ℝ) else 0)) ≤ energy X := by
  have h₁ : (∑ d ∈ diffs X, ∑ e ∈ diffs X,
      if P d = -Q e then (r X d : ℝ)^2 else 0) ≤ energy X :=
    sum_le_sum (fun d _ => one_match _ (fun e => P d = -Q e)
      (fun _ _ h h' => hQ (neg_injective (h.symm.trans h'))) _ (sq_nonneg _))
  have h₂ : (∑ d ∈ diffs X, ∑ e ∈ diffs X,
      if P d = -Q e then (r X e : ℝ)^2 else 0) ≤ energy X := by
    rw [sum_comm]
    exact sum_le_sum (fun e _ => one_match _ (fun d => P d = -Q e)
      (fun _ _ h h' => hP (h.trans h'.symm)) _ (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [two_mul (energy X)]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro d _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases h : P d = -Q e
  · simp only [if_pos h, mul_one]
    nlinarith [sq_nonneg ((r X d : ℝ) - r X e)]
  · simp [h]

theorem joint_bound (P Q : G →+ H) (hP : Function.Injective P) (hQ : Function.Injective Q)
    (X : Finset G) : (X.card : ℝ)^4 ≤ (joint P Q X).card * energy X := by
  have h := image_bound (X ×ˢ X) (fun p => P p.1 + Q p.2)
  rw [joint_collisions, card_product, Nat.cast_mul] at h
  rw [show (X.card : ℝ)^4 = ((X.card : ℝ) * X.card)^2 by ring]
  exact h.trans (mul_le_mul_of_nonneg_left (matched_le P Q hP hQ X) (by positivity))

noncomputable def box (n : ℕ) (B : Finset G) : Finset (Fin n → G) :=
  Fintype.piFinset fun _ => B

theorem diffs_box (n : ℕ) (B : Finset G) : diffs (box n B) = box n (diffs B) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_diffs.mp hz
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_diffs.mpr ⟨u i, Fintype.mem_piFinset.mp hu i, v i, Fintype.mem_piFinset.mp hv i, rfl⟩
  · intro hz
    have h : ∀ i, ∃ a b, a ∈ B ∧ b ∈ B ∧ a - b = z i := by
      intro i
      obtain ⟨a, ha, b, hb, he⟩ := mem_diffs.mp (Fintype.mem_piFinset.mp hz i)
      exact ⟨a, b, ha, hb, he⟩
    choose u v huv using h
    exact mem_diffs.mpr ⟨u, Fintype.mem_piFinset.mpr fun i => (huv i).1,
      v, Fintype.mem_piFinset.mpr fun i => (huv i).2.1, funext fun i => (huv i).2.2⟩

theorem r_box (n : ℕ) (B : Finset G) (z : Fin n → G) :
    r (box n B) z = ∏ i, r B (z i) := by
  have h : ((box n B).filter fun w => w + z ∈ box n B) =
      Fintype.piFinset (fun i => B.filter fun a => a + z i ∈ B) := by
    ext w
    simp only [mem_filter, box, Fintype.mem_piFinset, Pi.add_apply, forall_and]
  unfold r
  rw [h, Fintype.card_piFinset]

theorem energy_box (n : ℕ) (B : Finset G) : energy (box n B) = (energy B)^n := by
  unfold energy
  rw [diffs_box, sum_pow']
  refine sum_congr rfl fun z _ => ?_
  rw [r_box, Nat.cast_prod, prod_pow]

theorem joint_energy {n : ℕ} (hn : 1 ≤ n) (P Q : (Fin n → G) →+ H)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    {A : Finset G} (hA : A.Nonempty) :
    EnergyBound A (((joint P Q (box n A)).card : ℝ) ^ ((n : ℝ)⁻¹)) := by
  obtain ⟨a, ha⟩ := hA
  have hx : (box n A).Nonempty := ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha⟩
  have hpos : 0 < ((joint P Q (box n A)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ((hx.product hx).image _))
  constructor
  · exact Real.rpow_pos_of_pos hpos _
  intro B hB _
  have hE : 0 ≤ energy B := sum_nonneg fun _ _ => sq_nonneg _
  have hn' : n ≠ 0 := by omega
  apply le_of_pow_le_pow_left₀ hn' hE
  rw [div_pow, Real.rpow_inv_natCast_pow hpos.le hn', div_le_iff₀ hpos, mul_comm]
  have hm : box n B ⊆ box n A := Fintype.piFinset_subset _ _ (fun _ => hB)
  have hj : joint P Q (box n B) ⊆ joint P Q (box n A) :=
    image_mono _ (product_subset_product hm hm)
  have h := joint_bound P Q hP hQ (box n B)
  rw [energy_box, show (box n B).card = B.card^n from Fintype.card_piFinset_const _ _,
    Nat.cast_pow, ← pow_mul, Nat.mul_comm, pow_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hj))
    (pow_nonneg hE _))

end Ruzsa

