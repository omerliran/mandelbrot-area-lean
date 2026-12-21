module

public import MandelbrotArea.SurgeryRotationParseval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Uniform smallness of modulated prefixes in mean square
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase

variable {c t x y z w : ℂ} {n i j k m q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


/-- The mean square of the modulated prefixes is small relative to W²,
uniformly for every sufficiently large order and late cutoff. -/
public theorem average (s : InfiniteReturns c) (p : 0 < ε) :
    ∃ L > 0, ∀ᶠ n in atTop, ∀ q ≥ L, ∀ t : ℂ, IsPrimitiveRoot t q →
      (∑ k ∈ Finset.range q, ‖twisted c (t^k) (n+1)‖^2) ≤
        q * (ε * (Renorm.weights c n)^2) := by
  obtain ⟨L,v,G⟩ := Diffuse.residue s p
  refine ⟨L,v,?_⟩
  filter_upwards [G] with n a q e t h
  have l := v.trans_le e
  rw [energy l h]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  let b := fun j ↦ ∑ i ∈ Finset.range (n+1) with i%q=j, ‖dyn c i‖⁻¹
  have g : (∑ j ∈ Finset.range q, b j) = Renorm.weights c n := group l _
  calc
    _ ≤ ∑ j ∈ Finset.range q, ε * Renorm.weights c n * b j := by
      refine Finset.sum_le_sum fun j w ↦ ?_
      have d : ‖part (fun i ↦ (dyn c i)⁻¹) n q j‖ ≤ b j := by
        unfold part
        refine (norm_sum_le _ _).trans ?_
        simp only [norm_inv,b,le_refl]
      have u : b j ≤ ε * Renorm.weights c n := by
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt (Finset.mem_range.mp w),b] using a q e j
      rw [sq]
      exact mul_le_mul (d.trans u) d (norm_nonneg _) ((norm_nonneg _).trans (d.trans u))
    _ = _ := by rw [← Finset.mul_sum,g,mul_assoc,sq]
end Phase

end
end MandelbrotArea.Periods.Susceptibility
