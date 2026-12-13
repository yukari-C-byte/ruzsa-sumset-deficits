import Ruzsa.Basic

/-! The sharpness example after Theorem 1. Index n counts the pairs added
to the four starting integers, so k = 2(n + 2). -/

namespace Ruzsa
open Finset Filter

noncomputable def symmetricExample : ℕ → Finset ℤ :=
  Nat.rec {-3, -1, 1, 3} fun n A =>
    insert (10 ^ (n + 1)) (insert (-(10 ^ (n + 1))) A)

private lemma sym_zero : symmetricExample 0 = {-3,-1,1,3} := rfl

private lemma sym_succ (n : ℕ) :
    symmetricExample (n+1) = insert (10 ^ (n+1)) (insert (-(10 ^ (n+1))) (symmetricExample n)) :=
  rfl

private noncomputable def block (A : Finset ℤ) (t : ℤ) := (insert t A).image (t + ·)

private lemma block_card (A : Finset ℤ) (t : ℤ) (ht : t ∉ A) :
    (block A t).card = A.card + 1 := by
  unfold block
  rw [card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_insert_of_not_mem ht]

private lemma sums_insert (A : Finset ℤ) (t : ℤ) :
    sums (insert t A) = block A t ∪ sums A := by
  ext z
  rw [mem_sums, mem_union, block, mem_image, mem_sums]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact Or.inl ⟨b, hb, rfl⟩
    rcases mem_insert.mp hb with rfl | hb
    · exact Or.inl ⟨a, ha, add_comm _ _⟩
    exact Or.inr ⟨a, ha, b, hb, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · exact ⟨t, mem_insert_self _ _, a, ha, rfl⟩
    · exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, rfl⟩

private lemma sums_insert_pair (A : Finset ℤ) (L : ℤ) (hz : 0 ∈ sums A) :
    sums (insert L (insert (-L) A)) = block A L ∪ (block A (-L) ∪ sums A) := by
  rw [sums_insert, sums_insert]
  ext z
  simp only [mem_union, block, mem_image]
  constructor
  · rintro (⟨a, ha, rfl⟩ | h)
    · rcases mem_insert.mp ha with rfl | ha
      · exact Or.inl ⟨a, mem_insert_self _ _, rfl⟩
      rcases mem_insert.mp ha with rfl | ha
      · exact Or.inr (Or.inr (by simpa using hz))
      exact Or.inl ⟨a, mem_insert_of_mem ha, rfl⟩
    exact Or.inr h
  · rintro (⟨a, ha, rfl⟩ | h)
    · refine Or.inl ⟨a, ?_, rfl⟩
      simp only [mem_insert] at ha ⊢
      tauto
    exact Or.inr h

private lemma growth (A : Finset ℤ) (L : ℤ) (hL : 0 < L)
    (hb : ∀ a ∈ A, -L < 3*a ∧ 3*a < L) (hz : 0 ∈ sums A) :
    (insert L (insert (-L) A)).card = A.card + 2 ∧
    (sums (insert L (insert (-L) A))).card = (sums A).card + 2 * (A.card + 1) := by
  have hp : L ∉ A := fun h => by have := hb _ h; omega
  have hn : -L ∉ A := fun h => by have := hb _ h; omega
  have hs (z : ℤ) (hz : z ∈ sums A) : -(2*L) < 3*z ∧ 3*z < 2*L := by
    obtain ⟨a, ha, b, hb', rfl⟩ := mem_sums.mp hz
    have := hb _ ha
    have := hb _ hb'
    omega
  have lo (z : ℤ) (hz : z ∈ block A (-L)) : 3*z < -(2*L) := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp ha with rfl | ha
    · omega
    · have := hb _ ha; omega
  have hi (z : ℤ) (hz : z ∈ block A L) : 2*L < 3*z := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp ha with rfl | ha
    · omega
    · have := hb _ ha; omega
  have disLo : Disjoint (block A (-L)) (sums A) :=
    disjoint_left.mpr fun z h h' => not_lt_of_ge (lo z h).le (hs z h').1
  have disHi : Disjoint (block A L) (block A (-L) ∪ sums A) := by
    apply disjoint_left.mpr
    intro z h h'
    have := hi z h
    rcases mem_union.mp h' with h' | h'
    · have := lo z h'; omega
    · have := hs z h'; omega
  constructor
  · rw [card_insert_of_not_mem, card_insert_of_not_mem hn]
    exact fun h => (mem_insert.mp h).elim (fun _ => by omega) hp
  · rw [sums_insert_pair A L hz, card_union_of_disjoint disHi,
      card_union_of_disjoint disLo, block_card A L hp, block_card A _ hn]
    omega

private lemma example_symm (n : ℕ) :
    (1 : ℤ) ∈ symmetricExample n ∧ ∀ a ∈ symmetricExample n, -a ∈ symmetricExample n := by
  induction n with
  | zero =>
    simp only [sym_zero, mem_insert, mem_singleton]
    exact ⟨by decide, fun a h => by omega⟩
  | succ n ih =>
    rw [sym_succ]
    refine ⟨mem_insert_of_mem (mem_insert_of_mem ih.1), ?_⟩
    intro a ha
    simp only [mem_insert] at ha ⊢
    rcases ha with rfl | rfl | ha
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg _)
    · exact Or.inr (Or.inr (ih.2 a ha))

private lemma example_bounded (n : ℕ) :
    ∀ a ∈ symmetricExample n, -(10^(n+1)) < 3*a ∧ 3*a < 10^(n+1) := by
  induction n with
  | zero =>
    simp only [sym_zero, mem_insert, mem_singleton]
    intro a ha
    norm_num
    omega
  | succ n ih =>
    intro a ha
    rw [pow_succ (10 : ℤ) (n+1)]
    have hp : (0 : ℤ) < 10^(n+1) := by positivity
    simp only [sym_succ, mem_insert] at ha
    rcases ha with rfl | rfl | h
    · omega
    · omega
    · have := ih _ h; omega

private lemma example_counts (n : ℕ) :
    (symmetricExample n).card = 2*(n+2) ∧
    (sums (symmetricExample n)).card + 1 = 2*(n+2)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h1, hneg⟩ := example_symm n
    have hz : 0 ∈ sums (symmetricExample n) :=
      mem_sums.mpr ⟨1, h1, -1, hneg _ h1, add_neg_cancel _⟩
    have h := growth (symmetricExample n) (10^(n+1)) (by positivity) (example_bounded n) hz
    rw [sym_succ, h.1, h.2, ih.1]
    constructor
    · omega
    · rw [add_right_comm, ih.2]
      ring

/-- Exact cardinalities for every even k at least four. -/
theorem symmetric_counts (n : ℕ) :
    let A := symmetricExample n
    A.card = 2*(n+2) ∧ diffs A = sums A ∧
    ((diffs A).card : ℝ) = (A.card : ℝ)^2 / 2 - 1 ∧ plus A = (A.card : ℝ)/2 + 1 := by
  have he : diffs (symmetricExample n) = sums (symmetricExample n) := by
    ext z
    rw [mem_diffs, mem_sums]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, -b, (example_symm n).2 _ hb, (sub_eq_add_neg _ _).symm⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, -b, (example_symm n).2 _ hb, sub_neg_eq_add _ _⟩
  obtain ⟨hc, hs⟩ := example_counts n
  have h : ((sums (symmetricExample n)).card : ℝ) + 1 = 2*((n : ℝ)+2)^2 := by
    exact_mod_cast hs
  refine ⟨hc, he, ?_, ?_⟩
  · rw [he, hc]; push_cast; linarith
  · rw [plus, hc]; push_cast; linarith

private lemma example_small {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1/c < n) :
    let A := symmetricExample n
    ((diffs A).card : ℝ) * plus A ^ 2 < c * (A.card : ℝ)^5 := by
  let A := symmetricExample n
  let k := (A.card : ℝ)
  obtain ⟨hk, _, hd, hp⟩ := symmetric_counts n
  have hk' : k = 2*((n : ℝ)+2) := by
    dsimp only [k, A]
    exact_mod_cast hk
  have hn' := Nat.cast_nonneg (α := ℝ) n
  have h2 : 2 ≤ k := by linarith
  have hD : ((diffs A).card : ℝ) ≤ k^2 := by
    change ((diffs A).card : ℝ) = k^2 / 2 - 1 at hd
    linarith [sq_nonneg k]
  have hP : plus A ^ 2 ≤ k ^ 2 := by
    change plus A = k/2 + 1 at hp
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hc' : 1 < c * k := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp (hn.trans (by linarith))
  calc
    _ ≤ k^2 * k^2 := mul_le_mul hD hP (sq_nonneg _) (sq_nonneg _)
    _ < c * k^5 := by
      have hkpos : 0 < k := by linarith
      linarith [mul_lt_mul_of_pos_right hc' (pow_pos hkpos 4)]

/-- The normalized product tends to zero along the symmetric examples. -/
theorem symmetric_limit :
    Tendsto (fun n =>
      let A := symmetricExample n
      ((diffs A).card : ℝ) * plus A ^ 2 / (A.card : ℝ)^5)
      atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun c hc => ?_⟩
  · exact Eventually.of_forall fun n =>
      lt_of_lt_of_le hb (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (pow_nonneg (Nat.cast_nonneg _) _))
  obtain ⟨N, hN⟩ := exists_nat_gt (1/c)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hk : 0 < (symmetricExample n).card := by rw [(symmetric_counts n).1]; omega
  exact (div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hk) 5)).mpr
    (example_small hc (hN.trans_le (Nat.cast_le.mpr hn)))

/-- Even a strict half-threshold fails for every positive constant, with
arbitrarily large cardinalities. -/
theorem half_counterexample (c : ℝ) (hc : 0 < c) (M : ℕ) :
    ∃ A : Finset ℤ, A.Nonempty ∧ M ≤ A.card ∧
      ((diffs A).card : ℝ) < (A.card : ℝ)^2 / 2 ∧
      ((diffs A).card : ℝ) * plus A ^ 2 < c * (A.card : ℝ)^5 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1/c)
  let n := N + M
  obtain ⟨hk, _, hd, _⟩ := symmetric_counts n
  refine ⟨symmetricExample n, ⟨1, (example_symm n).1⟩, ?_, ?_, ?_⟩
  · rw [hk]; omega
  · rw [hd]; linarith
  · exact example_small hc (hN.trans_le (Nat.cast_le.mpr (Nat.le_add_right N M)))

end Ruzsa
