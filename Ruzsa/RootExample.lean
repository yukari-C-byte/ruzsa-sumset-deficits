import Ruzsa.Basic
import Mathlib.Data.Int.Interval

/-! The interval example following Lemma 2. The proposed pointwise
substitute for the shared-partner estimate fails at zero. -/

namespace Ruzsa
open Finset

noncomputable def rootExample (m : ℤ) : Finset ℤ :=
  insert 0 (insert (3*m-2) (insert (3*m-1) (Icc m (2*m-1))))

private lemma mem_root {m a : ℤ} :
    a ∈ rootExample m ↔ a = 0 ∨ a = 3*m-2 ∨ a = 3*m-1 ∨ (m ≤ a ∧ a ≤ 2*m-1) := by
  simp only [rootExample, mem_insert, mem_Icc]

private lemma root_card {m : ℤ} (hm : 8 ≤ m) : ((rootExample m).card : ℤ) = m+3 := by
  unfold rootExample
  rw [card_insert_of_not_mem, card_insert_of_not_mem, card_insert_of_not_mem, Int.card_Icc]
  · omega
  all_goals simp only [mem_insert, mem_Icc]; omega

private lemma root_nonzero {m a : ℤ} (hm : 8 ≤ m) (ha : a ∈ rootExample m)
    (hn : a ≠ 0) : m ≤ a := by
  rw [mem_root] at ha
  omega

private lemma root_top {m t : ℤ} (hm : 8 ≤ m) (ht : t ∈ rootExample m)
    (hle : 2*m ≤ t) : t = 3*m-2 ∨ t = 3*m-1 := by
  rw [mem_root] at ht
  omega

/-- Within the interval, count ordered pairs with a given sum. -/
noncomputable def middlePairs (m t : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc m (2*m-1)) ×ˢ (Icc m (2*m-1))).filter fun p => p.1 + p.2 = t

private lemma mem_middle {m t a b : ℤ} :
    (a,b) ∈ middlePairs m t ↔
    ((m ≤ a ∧ a ≤ 2*m-1) ∧ m ≤ b ∧ b ≤ 2*m-1) ∧ a + b = t := by
  simp only [middlePairs, mem_filter, mem_product, mem_Icc]

private lemma middle_card {m t : ℤ} (hm : 8 ≤ m) (ht : 3*m-2 ≤ t ∧ t ≤ 3*m-1) :
    ((middlePairs m t).card : ℤ) = t - 2*m + 1 := by
  have h : (middlePairs m t).card = (Icc m (t-m)).card := by
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨a,b⟩ hp
      rw [mem_middle] at hp
      change a ∈ Icc m (t-m)
      rw [mem_Icc]
      omega
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq (hac : a = c)
      rw [mem_middle] at hp hq
      exact Prod.ext hac (show b = d by omega)
    · intro a ha
      rw [mem_Icc] at ha
      exact ⟨(a,t-a), mem_middle.mpr (by omega), rfl⟩
  rw [h, Int.card_Icc]
  omega

private noncomputable def axes (B : Finset ℤ) : Finset (ℤ × ℤ) :=
  (({0} : Finset ℤ) ×ˢ B) ∪ ((B.erase 0) ×ˢ ({0} : Finset ℤ))

private lemma mem_axes {B : Finset ℤ} {a b : ℤ} :
    (a,b) ∈ axes B ↔ (a = 0 ∧ b ∈ B) ∨ ((a ≠ 0 ∧ a ∈ B) ∧ b = 0) := by
  simp only [axes, mem_union, mem_product, mem_singleton, mem_erase]

private lemma axes_card {B : Finset ℤ} (hz : 0 ∈ B) :
    ((axes B).card : ℤ) = 2*B.card - 1 := by
  have hd : Disjoint (({0} : Finset ℤ) ×ˢ B) ((B.erase 0) ×ˢ ({0} : Finset ℤ)) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ hp hq
    simp only [mem_product, mem_singleton, mem_erase] at hp hq
    exact hq.1.1 hp.1
  have := card_erase_add_one hz
  rw [axes, card_union_of_disjoint hd, card_product, card_product, card_singleton, one_mul, mul_one]
  omega

private lemma root_triples {m : ℤ} (hm : 8 ≤ m) :
    (triples (rootExample m) 0 : ℤ) = 4*m+4 := by
  let B := rootExample m
  have hz : (0 : ℤ) ∈ B := mem_insert_self _ _
  have e : ((B ×ˢ B).filter fun p => p.1 + p.2 - 0 ∈ B) =
      axes B ∪ (middlePairs m (3*m-2) ∪ middlePairs m (3*m-1)) := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_product, sub_zero, mem_union, mem_axes, mem_middle]
    constructor
    · rintro ⟨⟨ha,hb⟩,hs⟩
      by_cases ha0 : a = 0
      · exact .inl (.inl ⟨ha0, hb⟩)
      by_cases hb0 : b = 0
      · exact .inl (.inr ⟨⟨ha0, ha⟩, hb0⟩)
      have h1 := root_nonzero hm ha ha0
      have h2 := root_nonzero hm hb hb0
      have ht := root_top hm hs (by omega)
      right
      omega
    · rintro ((⟨rfl,hb⟩ | ⟨⟨_,ha⟩,rfl⟩) | (⟨⟨ha,hb⟩,h⟩ | ⟨⟨ha,hb⟩,h⟩))
      · simpa only [zero_add] using And.intro (And.intro hz hb) hb
      · simpa only [add_zero] using And.intro (And.intro ha hz) ha
      all_goals exact ⟨⟨mem_root.mpr (.inr (.inr (.inr ha))),
        mem_root.mpr (.inr (.inr (.inr hb)))⟩, mem_root.mpr (by omega)⟩
  have hd : Disjoint (middlePairs m (3*m-2)) (middlePairs m (3*m-1)) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ hp hq
    rw [mem_middle] at hp hq
    omega
  have ha : Disjoint (axes B) (middlePairs m (3*m-2) ∪ middlePairs m (3*m-1)) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ hp hq
    simp only [mem_axes, mem_union, mem_middle] at hp hq
    omega
  rw [triples, e, card_union_of_disjoint ha, card_union_of_disjoint hd]
  push_cast
  rw [axes_card hz, middle_card hm (by omega), middle_card hm (by omega)]
  have hB : (B.card : ℤ) = m + 3 := root_card hm
  omega

private lemma root_partners {m : ℤ} (hm : 8 ≤ m) :
    N (rootExample m) 0 = {3*m-2, 3*m-1} := by
  ext v
  rw [N, mem_filter, zero_add, mem_sums, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hv, a, ha, b, hb, h⟩
    rw [mem_erase] at ha hb
    have := root_nonzero hm ha.2 ha.1
    have := root_nonzero hm hb.2 hb.1
    exact root_top hm hv (by omega)
  · intro h
    refine ⟨mem_root.mpr (by omega), m, ?_, v-m, ?_, by omega⟩
    all_goals rw [mem_erase, mem_root]; omega

/-- Exact counts and strict failure of the pointwise square bound for all m ≥ 8. -/
theorem root_counterexample (m : ℤ) (hm : 8 ≤ m) :
    let B := rootExample m
    (0 : ℤ) ∈ B ∧ (B.card : ℤ) = m+3 ∧ N B 0 = {3*m-2, 3*m-1} ∧ q B 0 = 2 ∧
    ((middlePairs m (3*m-2)).card : ℤ) = m-1 ∧ ((middlePairs m (3*m-1)).card : ℤ) = m ∧
    (triples B 0 : ℤ) - 3*B.card + 2 = m-3 ∧
    (q B 0 : ℤ)^2 < (triples B 0 : ℤ) - 3*B.card + 2 := by
  have hq : q (rootExample m) 0 = 2 := by
    rw [q, root_partners hm, card_insert_of_not_mem, card_singleton]
    rw [mem_singleton]
    omega
  refine ⟨mem_insert_self _ _, root_card hm, root_partners hm, hq, ?_, ?_, ?_, ?_⟩
  · rw [middle_card hm (by omega)]; omega
  · rw [middle_card hm (by omega)]; omega
  · rw [root_triples hm, root_card hm]; omega
  · rw [hq, root_triples hm, root_card hm]
    norm_num
    omega

end Ruzsa
