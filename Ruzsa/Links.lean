import Ruzsa.Counting
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
The shared-partner count (Lemma 2). The neighbors of a vertex are a finset,
so a loop makes a single contribution. The first calculation is independent
of the additive group.
-/

namespace Ruzsa
open Finset

private lemma reciprocal_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (b - a) / a + (a - b) / b := by
  rw [div_add_div _ _ ha.ne' hb.ne']
  exact div_nonneg (by nlinarith [sq_nonneg (a - b)]) (mul_nonneg ha.le hb.le)

/-- On each edge from w to y charge (d_y - d_w) / d_w to w.
Summed over both orientations the charge is nonnegative. -/
private lemma graph_bound {α : Type*} (V : Finset α) (e : α → Finset α) (c : α → ℝ)
    (symm : ∀ w y, w ∈ V ∧ y ∈ e w ↔ w ∈ e y ∧ y ∈ V)
    (hc : ∀ w ∈ V, 0 ≤ c w)
    (edge : ∀ w ∈ V, ∀ y ∈ e w, ((e y).card : ℝ) - 1 ≤ c w) :
    ∑ w ∈ V, max (((e w).card : ℝ) - 1) 0 ≤ ∑ w ∈ V, c w := by
  let d (w : α) := ((e w).card : ℝ)
  let f (w y : α) := (d y - d w) / d w
  have pos {w y} (h : y ∈ e w) : 0 < d w := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨y, h⟩)
  have swap : (∑ w ∈ V, ∑ y ∈ e w, f w y) = ∑ y ∈ V, ∑ w ∈ e y, f w y :=
    sum_comm' symm
  have total : 0 ≤ ∑ w ∈ V, ∑ y ∈ e w, f w y := by
    have h : 0 ≤ ∑ w ∈ V, ∑ y ∈ e w, (f w y + f y w) := by
      refine sum_nonneg fun w hw => sum_nonneg fun y hy => ?_
      exact reciprocal_pair (pos hy) (pos ((symm w y).mp ⟨hw, hy⟩).1)
    simp_rw [sum_add_distrib] at h
    linarith
  refine (le_add_of_nonneg_right total).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  by_cases he : (e w).Nonempty
  · obtain ⟨y, hy⟩ := he
    have hd := pos hy
    have h1 : 1 ≤ d w := by
      dsimp only [d]
      exact_mod_cast (show 1 ≤ (e w).card from card_pos.mpr ⟨y, hy⟩)
    change max (d w - 1) 0 + _ ≤ _
    rw [max_eq_left (sub_nonneg.mpr h1)]
    calc
      _ ≤ d w - 1 + ∑ _y ∈ e w, (c w + 1 - d w) / d w := by
        refine add_le_add_left (sum_le_sum fun z hz => ?_) _
        have h' : d z - 1 ≤ c w := edge w hw z hz
        exact div_le_div_of_nonneg_right (by linarith) hd.le
      _ = c w := by
        rw [sum_const, nsmul_eq_mul]
        change d w - 1 + d w * _ = _
        rw [mul_div_cancel₀ _ hd.ne']
        ring
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, sum_empty]
    simpa using hc w hw

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] in
private lemma erase_one {B : Finset G} {x : G} (hx : x ∈ B) :
    ((B.erase x).card : ℝ) = (B.card : ℝ) - 1 := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast card_erase_add_one hx

/-- Neighbors in the link at x, as a subset of B without x. -/
noncomputable def link (B : Finset G) (x y : G) : Finset G :=
  (B.erase x).filter fun w => w + (y - x) ∈ B

private lemma link_symm (B : Finset G) (x w y : G) :
    w ∈ B.erase x ∧ y ∈ link B x w ↔ w ∈ link B x y ∧ y ∈ B.erase x := by
  simp only [link, mem_filter, ← add_sub_assoc, add_comm y w]
  tauto

private lemma link_degree {B : Finset G} {x y : G} (hx : x ∈ B) (hy : y ∈ B) :
    ((link B x y).card : ℝ) = (r B (y - x) : ℝ) - 1 := by
  unfold link r
  rw [filter_erase, erase_one]
  exact mem_filter.mpr ⟨hx, by rw [add_comm, sub_add_cancel]; exact hy⟩

/-- Equation (7). All neighbors of y other than w inject into the common
partners of w and x. Neither doubling nor negation needs to be fixed-point-free. -/
theorem links_edge {B : Finset G} {x y w : G} (hy : y ∈ B.erase x)
    (hw : w ∈ link B x y) :
    ((link B x y).card : ℝ) - 1 ≤ ((N B w ∩ N B x).card : ℝ) := by
  rw [← erase_one hw]
  suffices ((link B x y).erase w).card ≤ (N B w ∩ N B x).card by exact_mod_cast this
  refine card_le_card_of_injOn (fun z => z + (y - x)) ?_ ?_
  · intro z hz
    obtain ⟨hzw, hzn⟩ := mem_erase.mp hz
    obtain ⟨hzx, hv⟩ := mem_filter.mp hzn
    have hu := (mem_filter.mp hw).2
    have huw : w + (y - x) ≠ w := by
      intro he
      exact (mem_erase.mp hy).1 (sub_eq_zero.mp (add_left_cancel (he.trans (add_zero w).symm)))
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨hv, ?_⟩, mem_filter.mpr ⟨hv, ?_⟩⟩
    · exact mem_sums.mpr ⟨z, mem_erase.mpr ⟨hzw, (mem_erase.mp hzx).2⟩,
        w + (y - x), mem_erase.mpr ⟨huw, hu⟩,
        add_left_comm z w (y - x)⟩
    · exact mem_sums.mpr ⟨z, hzx, y, hy, by
        change z + y = x + (z + (y - x))
        rw [add_left_comm x, add_comm x, sub_add_cancel]⟩
  · exact fun _ _ _ _ h => add_right_cancel h

private lemma partner_mem {B : Finset G} {x v : G} (hv : v ∈ N B x) : v ∈ B :=
  (mem_filter.mp hv).1

private lemma common_sum {B : Finset G} {x : G} (hx : x ∈ B) :
    (∑ w ∈ B.erase x, ((N B w ∩ N B x).card : ℝ)) =
      ∑ v ∈ N B x, ((q B v : ℝ) - 1) := by
  have h : ∀ w v, w ∈ B.erase x ∧ v ∈ N B w ∩ N B x ↔
      w ∈ (N B v).erase x ∧ v ∈ N B x := by
    intro w v
    simp only [mem_erase, mem_inter]
    constructor
    · rintro ⟨⟨hwx, hw⟩, hvw, hvx⟩
      exact ⟨⟨hwx, N_symm hw hvw⟩, hvx⟩
    · rintro ⟨⟨hwx, hwv⟩, hvx⟩
      exact ⟨⟨hwx, partner_mem hwv⟩, N_symm (partner_mem hvx) hwv, hvx⟩
  calc
    _ = ∑ w ∈ B.erase x, ∑ _v ∈ N B w ∩ N B x, (1 : ℝ) := by simp
    _ = ∑ v ∈ N B x, ∑ _w ∈ (N B v).erase x, (1 : ℝ) := sum_comm' h
    _ = _ := by
      refine sum_congr rfl fun v hv => ?_
      rw [sum_const, nsmul_eq_mul, mul_one, erase_one (N_symm hx hv)]
      rfl

/-- Equation (5), with the real positive part taken after the cast. -/
theorem links_root {B : Finset G} {x : G} (hx : x ∈ B) :
    ∑ y ∈ B.erase x, max ((r B (y - x) : ℝ) - 2) 0 ≤
      ∑ v ∈ N B x, ((q B v : ℝ) - 1) := by
  rw [← common_sum hx]
  refine le_trans ?_ (graph_bound (B.erase x) (link B x)
    (fun w => ((N B w ∩ N B x).card : ℝ)) (link_symm B x) (fun _ _ => Nat.cast_nonneg _)
    (fun w hw y hy => links_edge ((link_symm B x w y).mp ⟨hw, hy⟩).2
      ((link_symm B x w y).mp ⟨hw, hy⟩).1))
  refine sum_le_sum fun y hy => ?_
  rw [link_degree hx (mem_erase.mp hy).2, sub_sub, one_add_one_eq_two]

private lemma sum_partners (B : Finset G) (f : G → ℝ) :
    (∑ x ∈ B, ∑ v ∈ N B x, f v) = ∑ v ∈ B, (q B v : ℝ) * f v := by
  have h : ∀ x v, x ∈ B ∧ v ∈ N B x ↔ x ∈ N B v ∧ v ∈ B := by
    intro x v
    exact ⟨fun ⟨hx, hv⟩ => ⟨N_symm hx hv, partner_mem hv⟩,
      fun ⟨hx, hv⟩ => ⟨partner_mem hx, N_symm hv hx⟩⟩
  calc
    _ = ∑ v ∈ B, ∑ _x ∈ N B v, f v := sum_comm' h
    _ = _ := by simp only [sum_const, nsmul_eq_mul, q]

/-- First inequality of (6). Sum (5) over roots and group the left hand side
by nonzero directed difference, and the right by partner. -/
theorem links_square (B : Finset G) :
    ∑ d ∈ (diffs B).erase 0, (r B d : ℝ) * max ((r B d : ℝ) - 2) 0 ≤
      ∑ x ∈ B, (q B x : ℝ) * ((q B x : ℝ) - 1) := by
  let f (d : G) : ℝ := if d = 0 then 0 else max ((r B d : ℝ) - 2) 0
  calc
    _ = ∑ d ∈ diffs B, (r B d : ℝ) * f d := by
      refine Eq.trans ?_ (sum_subset (erase_subset (0 : G) (diffs B)) ?_)
      · refine sum_congr rfl fun d hd => ?_
        simp only [f, if_neg (mem_erase.mp hd).1]
      · intro d hd hn
        have : d = 0 := by_contra fun h => hn (mem_erase.mpr ⟨h, hd⟩)
        simp [this, f]
    _ = ∑ x ∈ B, ∑ y ∈ B, f (y - x) := sum_r_mul B f
    _ ≤ ∑ x ∈ B, ∑ v ∈ N B x, ((q B v : ℝ) - 1) := by
      refine sum_le_sum fun x hx => ?_
      rw [← sum_subset (erase_subset x B) (f := fun y => f (y - x)) (by
        intro y hy hn
        have : y = x := by_contra fun h => hn (mem_erase.mpr ⟨h, hy⟩)
        simp [this, f])]
      refine le_trans (sum_le_sum fun y hy => ?_) (links_root hx)
      simp only [f, if_neg (sub_ne_zero.mpr (mem_erase.mp hy).1), le_refl]
    _ = _ := sum_partners B (fun v => (q B v : ℝ) - 1)

end Ruzsa
