import Ruzsa.Basic

/-! Lemma 3. Both orientations are counted explicitly. No assumption on
the negation map away from zero is used. -/
noncomputable section
namespace Ruzsa
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The differences from x to C that remain in C - C. -/
noncomputable def retained (C : Finset G) (x : G) : Finset G :=
  (C.image (fun a => x - a)) ∩ diffs C

/-- Differences lost in both orientations, counted once in their intersection. -/
noncomputable def overlap (C : Finset G) (x : G) : Finset G :=
  (C.image (fun a => x - a) ∩ C.image (fun b => b - x)) \ diffs C

private theorem neg_diff {C : Finset G} {d : G} (hd : d ∈ diffs C) :
    -d ∈ diffs C := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_diffs.mp hd
  exact mem_diffs.mpr ⟨b, hb, a, ha, (neg_sub a b).symm⟩

private theorem support_insert {C : Finset G} (hne : C.Nonempty) (x : G) :
    diffs (insert x C) =
      (C.image (fun a => x - a) ∪ C.image (fun a => a - x)) ∪ diffs C := by
  ext d
  constructor
  · intro hd
    obtain ⟨a, ha0, b, hb0, rfl⟩ := mem_diffs.mp hd
    rcases mem_insert.mp ha0 with rfl | ha <;> rcases mem_insert.mp hb0 with rfl | hb
    · obtain ⟨y, hy⟩ := hne
      exact mem_union.mpr (.inr (mem_diffs.mpr ⟨y, hy, y, hy, by simp⟩))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image_of_mem _ hb))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem _ ha))))
    · exact mem_union.mpr (.inr (mem_diffs.mpr ⟨_, ha, _, hb, rfl⟩))
  · intro hd
    apply mem_diffs.mpr
    rcases mem_union.mp hd with hd | hd
    · rcases mem_union.mp hd with hd | hd
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
        exact ⟨x, mem_insert_self .., a, mem_insert_of_mem ha, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
        exact ⟨a, mem_insert_of_mem ha, x, mem_insert_self .., rfl⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_diffs.mp hd
      exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, rfl⟩

theorem diff_lost {C : Finset G} (hne : C.Nonempty) (x : G) :
    (diffs (insert x C)).card + 2 * (retained C x).card + (overlap C x).card =
      (diffs C).card + 2 * C.card := by
  let U := C.image (fun a => x - a)
  let W := C.image (fun a => a - x)
  let H := diffs C
  have hw : W \ H = (U \ H).image Neg.neg := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd, hnot⟩ := mem_sdiff.mp hd
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
      refine mem_image.mpr ⟨x - a, mem_sdiff.mpr ⟨mem_image_of_mem _ ha, ?_⟩, neg_sub ..⟩
      intro h
      exact hnot (by simpa only [neg_sub] using neg_diff h)
    · intro hd
      obtain ⟨d, hd1, rfl⟩ := mem_image.mp hd
      obtain ⟨hd2, hnot⟩ := mem_sdiff.mp hd1
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd2
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨a, ha, (neg_sub ..).symm⟩, ?_⟩
      intro h
      exact hnot (by simpa only [neg_neg] using neg_diff h)
  have hu : U.card = C.card := card_image_of_injective _ fun _ _ h => sub_right_inj.mp h
  have hww : (W \ H).card = (U \ H).card := by
    rw [hw, card_image_of_injective _ neg_injective]
  have hs := card_union_add_card_inter (U \ H) (W \ H)
  rw [show (U \ H) ∪ (W \ H) = (U ∪ W) \ H by
        ext d; simp only [mem_union, mem_sdiff]; tauto,
      show (U \ H) ∩ (W \ H) = (U ∩ W) \ H by
        ext d; simp only [mem_inter, mem_sdiff]; tauto, hww] at hs
  rw [support_insert hne]
  change ((U ∪ W) ∪ H).card + 2 * (U ∩ H).card + ((U ∩ W) \ H).card =
    H.card + 2 * C.card
  have h₁ := card_sdiff_add_card (U ∪ W) H
  have h₂ := card_sdiff_add_card_inter U H
  omega

theorem diff_exact {B : Finset G} {x : G} (hx : x ∈ B) (hj : 2 ≤ B.card) :
    minus B - minus (B.erase x) =
      2 * ((retained (B.erase x) x).card : ℝ) + (overlap (B.erase x) x).card := by
  have hc := card_erase_add_one hx
  have h := diff_lost (C := B.erase x) (card_pos.mp (by omega)) x
  rw [insert_erase hx] at h
  have h' := congrArg (fun n : ℕ => (n : ℝ)) h
  have hc' := congrArg (fun n : ℕ => (n : ℝ)) hc
  push_cast at h' hc'
  unfold minus
  rw [← hc']
  linarith

theorem diff_integral {B : Finset G} {x : G} (hx : x ∈ B) (hj : 2 ≤ B.card) :
    ∃ n : ℕ, minus B - minus (B.erase x) = n := by
  refine ⟨2 * (retained (B.erase x) x).card + (overlap (B.erase x) x).card, ?_⟩
  rw [diff_exact hx hj]
  push_cast
  rfl

/-- Pairs avoiding x are recovered from two retained differences, except
when their sum is 2x and a single lost difference determines the pair. -/
private theorem pairs_avoiding {C : Finset G} {x a b : G} (ha : a ∈ C) (hb : b ∈ C)
    (hc : a + b - x ∈ insert x C) :
    (a, b) ∈ ((retained C x ×ˢ retained C x).image
      (fun p => (x - p.1, x - p.2))) ∪
      ((overlap C x).image fun d => (x - d, x + d)) := by
  have hin (ha' : x - a ∈ diffs C) (hb' : x - b ∈ diffs C) :
      (a,b) ∈ (retained C x ×ˢ retained C x).image
          (fun p => (x - p.1, x - p.2)) := by
    refine mem_image.mpr ⟨(x - a, x - b), mem_product.mpr
      ⟨mem_inter.mpr ⟨mem_image_of_mem _ ha, ha'⟩,
       mem_inter.mpr ⟨mem_image_of_mem _ hb, hb'⟩⟩, ?_⟩
    simp only [sub_sub_self]
  apply mem_union.mpr
  rcases mem_insert.mp hc with h | hc
  · have e : x - a = b - x := by
      calc
        x - a = (a + b - x) - a := congrArg (· - a) h.symm
        _ = b - x := by abel
    by_cases hd : x - a ∈ diffs C
    · left
      apply hin hd
      rw [e] at hd
      simpa only [neg_sub] using neg_diff hd
    · right
      refine mem_image.mpr ⟨x - a, mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨mem_image_of_mem _ ha, mem_image.mpr ⟨b, hb, e.symm⟩⟩, hd⟩, ?_⟩
      dsimp
      rw [sub_sub_self, e]
      congr 1
      abel
  · left
    exact hin (mem_diffs.mpr ⟨b, hb, _, hc, by abel⟩)
      (mem_diffs.mpr ⟨a, ha, _, hc, by abel⟩)

theorem triples_le {B : Finset G} {x : G} (hx : x ∈ B) :
    (triples B x : ℝ) ≤ 2 * B.card - 1 + (retained (B.erase x) x).card ^ 2 +
      (overlap (B.erase x) x).card := by
  let C := B.erase x
  let I := retained C x
  let T := overlap C x
  let f : G × G → G × G := fun p => (x - p.1, x - p.2)
  let g : G → G × G := fun d => (x - d, x + d)
  let Z := ({x} ×ˢ B) ∪ (C ×ˢ {x})
  have hz : Z.card ≤ B.card + C.card := by
    simpa only [card_product, card_singleton, one_mul, mul_one] using
      card_union_le (({x} : Finset G) ×ˢ B) (C ×ˢ {x})
  have h : triples B x ≤ B.card + C.card + (I.card * I.card + T.card) := by
    calc
      triples B x ≤ (Z ∪ (((I ×ˢ I).image f) ∪ T.image g)).card := by
        apply card_le_card
        rintro ⟨a, b⟩ h
        obtain ⟨hab, hc⟩ := mem_filter.mp h
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        apply mem_union.mpr
        by_cases hax : a = x
        · exact .inl (mem_union.mpr (.inl (mem_product.mpr ⟨mem_singleton.mpr hax, hb⟩)))
        have ha' : a ∈ C := mem_erase.mpr ⟨hax, ha⟩
        by_cases hbx : b = x
        · exact .inl (mem_union.mpr (.inr (mem_product.mpr ⟨ha', mem_singleton.mpr hbx⟩)))
        right
        apply pairs_avoiding ha' (mem_erase.mpr ⟨hbx, hb⟩)
        rw [insert_erase hx]
        exact hc
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add hz
                ((card_union_le _ _).trans (Nat.add_le_add
                  (card_image_le.trans (card_product I I).le) card_image_le)))
  have hc : C.card + 1 = B.card := card_erase_add_one hx
  have h' := congrArg (fun n : ℕ => (n : ℝ)) hc
  have h'' : (triples B x : ℝ) ≤ (B.card : ℝ) + C.card + (I.card * (I.card : ℝ) + T.card) :=
    by exact_mod_cast h
  push_cast at h'
  change _ ≤ 2 * (B.card : ℝ) - 1 + (I.card : ℝ) ^ 2 + T.card
  linarith

theorem diff_step {B : Finset G} {x : G} (hx : x ∈ B) (hj : 2 ≤ B.card) :
    2 * Real.sqrt (max ((triples B x : ℝ) - 2 * B.card) 0) ≤ minus B - minus (B.erase x) := by
  rw [diff_exact hx hj]
  have h := triples_le hx
  have hi : 0 ≤ ((retained (B.erase x) x).card : ℝ) := by positivity
  have ht : 0 ≤ ((overlap (B.erase x) x).card : ℝ) := by positivity
  generalize ((retained (B.erase x) x).card : ℝ) = i at *
  generalize ((overlap (B.erase x) x).card : ℝ) = t at *
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 1/2 by norm_num)
  rw [← mul_assoc, show (1/2 : ℝ) * 2 = 1 by norm_num, one_mul]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · exact max_le (by nlinarith [sq_nonneg (t/2 - 1)]) (sq_nonneg _)

end Ruzsa

