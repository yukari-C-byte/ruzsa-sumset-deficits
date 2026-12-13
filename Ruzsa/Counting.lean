import Ruzsa.Basic

noncomputable section
open Finset
namespace Ruzsa
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Another unordered representation, modulo swapping the two entries only. -/
theorem partner_iff {B : Finset G} {x v : G} :
    v ∈ N B x ↔ v ∈ B ∧ ∃ a ∈ B, ∃ b ∈ B, a + b = x + v ∧
      ¬ ((a = x ∧ b = v) ∨ (a = v ∧ b = x)) := by
  rw [N, mem_filter, mem_sums]
  constructor
  · rintro ⟨hv, a, ha, b, hb, he⟩
    exact ⟨hv, a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, he, by
      rintro (h|h)
      · exact (mem_erase.mp ha).1 h.1
      · exact (mem_erase.mp hb).1 h.2⟩
  · rintro ⟨hv, a, ha, b, hb, he, hn⟩
    refine ⟨hv, a, mem_erase.mpr ⟨?_, ha⟩, b, mem_erase.mpr ⟨?_, hb⟩, he⟩
    · rintro rfl
      exact hn (.inl ⟨rfl, add_left_cancel he⟩)
    · rintro rfl
      rw [add_comm a] at he
      exact hn (.inr ⟨add_left_cancel he, rfl⟩)

theorem N_symm {B : Finset G} {x v : G} (hx : x ∈ B) (hv : v ∈ N B x) :
    x ∈ N B v := by
  obtain ⟨_, a, ha, b, hb, he, hn⟩ := partner_iff.mp hv
  exact partner_iff.mpr ⟨hx, a, ha, b, hb, he.trans (add_comm _ _), hn ∘ Or.symm⟩

theorem sum_r_mul (B : Finset G) (f : G → ℝ) :
    ∑ d ∈ diffs B, (r B d : ℝ) * f d = ∑ x ∈ B, ∑ y ∈ B, f (y - x) := by
  calc
    _ = ∑ d ∈ diffs B, ∑ x ∈ B, if x + d ∈ B then f d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      symm
      refine sum_bij (fun y _ => y - x) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro y hy
        exact mem_filter.mpr ⟨mem_diffs.mpr ⟨y, hy, x, hx, rfl⟩, by simpa using hy⟩
      · intro a _ b _ he
        exact sub_left_injective he
      · intro d hd
        exact ⟨x+d, (mem_filter.mp hd).2, by simp⟩

end Ruzsa
