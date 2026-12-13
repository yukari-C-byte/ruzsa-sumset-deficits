import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! All supports are images of the full Cartesian square. The two
deficits are used on nonempty sets only. -/
noncomputable section
open Finset
namespace Ruzsa
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def sums (B : Finset G) := (B ×ˢ B).image fun p => p.1 + p.2
noncomputable def diffs (B : Finset G) := (B ×ˢ B).image fun p => p.1 - p.2
noncomputable def plus (B : Finset G) : ℝ := (B.card : ℝ) * (B.card + 1) / 2 - (sums B).card
noncomputable def minus (B : Finset G) : ℝ := (B.card : ℝ) * (B.card - 1) + 1 - (diffs B).card
noncomputable def N (B : Finset G) (x : G) := B.filter fun v => x + v ∈ sums (B.erase x)
noncomputable def q (B : Finset G) (x : G) : ℕ := (N B x).card
noncomputable def r (B : Finset G) (d : G) : ℕ := (B.filter fun w => w + d ∈ B).card
noncomputable def triples (B : Finset G) (x : G) : ℕ :=
  ((B ×ˢ B).filter fun p => p.1 + p.2 - x ∈ B).card
noncomputable def energy (B : Finset G) : ℝ := ∑ d ∈ diffs B, (r B d : ℝ)^2
noncomputable def EnergyBound (A : Finset G) (V : ℝ) : Prop :=
  0 < V ∧ ∀ B ⊆ A, B.Nonempty → (B.card : ℝ)^4 / V ≤ energy B

theorem mem_sums {A : Finset G} {z : G} :
    z ∈ sums A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = z := by
  simp [sums, Prod.exists, and_assoc]
theorem mem_diffs {A : Finset G} {z : G} :
    z ∈ diffs A ↔ ∃ a ∈ A, ∃ b ∈ A, a - b = z := by
  simp [diffs, Prod.exists, and_assoc]

end Ruzsa
