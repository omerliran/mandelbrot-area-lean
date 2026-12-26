-- Adapted for Lean 4.35.0 in the Mandelbrot area project.
/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Generation of level-one forms by the Eisenstein series

The generation proof and the graded discriminant factorization below are adapted from
Mathlib 4.36, NumberTheory/ModularForms/LevelOne/GradedRing.lean and DimensionFormula.lean.
-/

public noncomputable section

open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries
open scoped MatrixGroups

namespace ModularForm

variable {k : ℤ}

/-- In the graded ring `⨁ k, ModularForm 𝒮ℒ k`, a cusp form of weight `k` is `Δ` times the
form of weight `k - 12` that `CuspForm.discriminantEquiv` attaches to it. -/
lemma cuspForm_eq_discriminant_mul (g : CuspForm 𝒮ℒ k) :
    DirectSum.of (ModularForm 𝒮ℒ) k g = DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant *
      DirectSum.of (ModularForm 𝒮ℒ) (k - 12) (CuspForm.discriminantEquiv g) := by
  rw [DirectSum.of_mul_of]
  symm
  -- The degrees agree as `12 + (k - 12) = k`, and `mcast` along this identity does not change
  -- the underlying function, so the coercion goal is definitionally `Δ * (g / Δ) = g`.
  refine DirectSum.of_eq_of_gradedMonoid_eq (gradedMonoid_eq_of_cast (add_sub_cancel _ _) ?_)
  exact DFunLike.coe_injective (discriminant_mul_discriminantEquiv _)

/-! ### `E₄` and `E₆` generate the graded ring -/

/-- The evaluation homomorphism from `ℂ[X₀, X₁]` to the graded ring `⨁ k, ModularForm 𝒮ℒ k` of
level-1 modular forms, sending `X₀ = MvPolynomial.X 0` to `E₄` (in weight `4`) and
`X₁ = MvPolynomial.X 1` to `E₆` (in weight `6`). It is surjective (`evalE₄E₆_surjective`). -/
def evalE₄E₆ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] DirectSum ℤ (ModularForm 𝒮ℒ) :=
  MvPolynomial.aeval ![DirectSum.of (ModularForm 𝒮ℒ) 4 E₄, DirectSum.of (ModularForm 𝒮ℒ) 6 E₆]

/-- `evalE₄E₆` sends `X 0` to `E₄`, in weight `4` of the graded ring `⨁ k, ModularForm 𝒮ℒ k`. -/
@[simp]
lemma evalE₄E₆_X_zero : evalE₄E₆ (MvPolynomial.X 0) = DirectSum.of (ModularForm 𝒮ℒ) 4 E₄ :=
  MvPolynomial.aeval_X _ 0

/-- `evalE₄E₆` sends `X 1` to `E₆`, in weight `6` of the graded ring `⨁ k, ModularForm 𝒮ℒ k`. -/
@[simp]
lemma evalE₄E₆_X_one : evalE₄E₆ (MvPolynomial.X 1) = DirectSum.of (ModularForm 𝒮ℒ) 6 E₆ :=
  MvPolynomial.aeval_X _ 1

private def discriminantPoly : MvPolynomial (Fin 2) ℂ :=
  (1 / 1728 : ℂ) • (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2)

private lemma evalE₄E₆_discriminantPoly : evalE₄E₆ discriminantPoly =
    DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant := by
  simp [discriminantPoly, discriminant_eq_E₄_cube_sub_E₆_sq_graded]

private lemma discriminant_mem_range : DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant ∈
    evalE₄E₆.range :=
  ⟨discriminantPoly, evalE₄E₆_discriminantPoly⟩

private lemma exists_mem_range_coeff_zero_eq_one {k : ℕ} (hk : Even k) (h2 : k ≠ 2) :
    ∃ m : ModularForm 𝒮ℒ k, DirectSum.of _ _ m ∈ evalE₄E₆.range ∧ (qExpansion 1 m).coeff 0 = 1 := by
  -- Take `m = E₄ ^ a * E₆ ^ b` with `4 * a + 6 * b = k`: here `b = 1` exactly when
  -- `k ≡ 2 [MOD 4]`, and then `k ≠ 2` gives `1 ≤ k / 4`.
  rw [Nat.even_iff] at hk
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 4 * a + 6 * b = k := ⟨k / 4 - k % 4 / 2, k % 4 / 2, by lia⟩
  -- `E₄ ^ a * E₆ ^ b` has degree `a • 4 + b • 6 = k`, so it is its own weight-`k` component.
  have h : DirectSum.of _ (k : ℤ) (evalE₄E₆ (.X 0 ^ a * .X 1 ^ b) k) =
      evalE₄E₆ (.X 0 ^ a * .X 1 ^ b) := by
    rw [map_mul, map_pow, map_pow, evalE₄E₆_X_zero, evalE₄E₆_X_one, DirectSum.ofPow,
      DirectSum.ofPow, DirectSum.of_mul_of, show (k : ℤ) = a • 4 + b • 6 by lia,
      DirectSum.of_eq_same]
  refine ⟨evalE₄E₆ (.X 0 ^ a * .X 1 ^ b) k, h.symm ▸ ⟨_, rfl⟩, ?_⟩
  -- Transport along `qExpansionRingHom`; both Eisenstein series have constant term `1`.
  rw [← qExpansionRingHom_apply one_pos one_mem_strictPeriods_SL, h]
  simpa using
    congr($(E_qExpansion_coeff_zero _ ⟨2, rfl⟩) ^ a * $(E_qExpansion_coeff_zero _ ⟨3, rfl⟩) ^ b)

private lemma directSum_of_mem_range (k : ℤ) (f : ModularForm 𝒮ℒ k) :
    DirectSum.of _ k f ∈ evalE₄E₆.range := by
  induction k using Int.strongRec (m := 0) with
  | lt k hk => simp [rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero hk) f]
  | ge k hk ih =>
    lift k to ℕ using hk
    by_cases hodd : Odd k
    · simp [levelOne_odd_weight_eq_zero hodd.natCast f]
    obtain rfl | h2 := eq_or_ne k 2
    · simp [rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f]
    -- `f` minus its constant term times `m` is a cusp form `g`, and `g` is `Δ` times the form
    -- `g / Δ` of weight `k - 12`, which lies in the range by `ih`.
    obtain ⟨m, hm, hm1⟩ := exists_mem_range_coeff_zero_eq_one (Nat.not_odd_iff_even.mp hodd) h2
    obtain ⟨g, hg⟩ := sub_smul_isCuspForm f m hm1
    rw [← sub_add_cancel f ((qExpansion 1 f).coeff 0 • m), ← hg, map_add, DirectSum.of_smul,
      CuspForm.toModularFormₗ_eq_coe, cuspForm_eq_discriminant_mul]
    exact add_mem (mul_mem discriminant_mem_range (ih _ (by lia) _)) (Subalgebra.smul_mem _ hm _)

/-- The evaluation homomorphism `evalE₄E₆` is surjective: every element of the graded ring
`⨁ k, ModularForm 𝒮ℒ k`, i.e. every finite sum of level-1 modular forms of possibly different
weights, is a polynomial in `E₄` and `E₆`. -/
theorem evalE₄E₆_surjective : Function.Surjective evalE₄E₆ := fun x ↦
  evalE₄E₆.mem_range.mp <| DirectSum.induction_on x (zero_mem _) directSum_of_mem_range
    fun _ _ ↦ add_mem

end ModularForm
