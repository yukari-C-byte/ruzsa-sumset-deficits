import Ruzsa.Images
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A nonzero integer determinant suffices for injectivity on ℤ^n. -/
noncomputable section
namespace Ruzsa

variable {n : ℕ}

noncomputable def intHom (M : Matrix (Fin n) (Fin n) ℤ) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun := M.mulVec
  map_zero' := M.mulVec_zero
  map_add' := M.mulVec_add

theorem intHom_injective {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) :
    Function.Injective (intHom M) := by
  intro u v huv
  change M.mulVec u = M.mulVec v at huv
  have h := congrArg M.adjugate.mulVec huv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec] at h
  exact funext fun i => mul_left_cancel₀ hM (congrFun h i)

theorem matrix_energy (hn : 1 ≤ n) (M N : Matrix (Fin n) (Fin n) ℤ)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) {A : Finset ℤ} (hA : A.Nonempty) :
    EnergyBound A (((joint (intHom M) (intHom N) (box n A)).card : ℝ) ^ ((n : ℝ)⁻¹)) :=
  joint_energy hn (intHom M) (intHom N) (intHom_injective hM) (intHom_injective hN) hA

end Ruzsa
