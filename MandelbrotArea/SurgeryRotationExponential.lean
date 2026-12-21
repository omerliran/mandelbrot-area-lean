module

public import MandelbrotArea.SurgeryRotationPowers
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
# An absolutely convergent multiplier through the unit circle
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


@[expose] public def block (a : ℕ → ℂ) (k n : ℕ) := rowPower a k n / (k.factorial : ℂ)

@[expose] public def expRow (a : ℕ → ℂ) (n : ℕ) := ∑' k, block a k n

public lemma block_sum (h : Summable a) : Summable (uncurry (block a)) := by
  apply Summable.of_norm
  simp only [uncurry, block]
  apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
  refine ⟨fun i ↦ ((row_sum h i).div_const (i.factorial:ℂ)).norm,?_⟩
  apply Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    _ (NormedSpace.expSeries_div_hasSum_exp (size a)).summable
  intro k
  simp only [norm_div,Complex.norm_natCast,tsum_div_const]
  exact div_le_div_of_nonneg_right (row_size h k) (by positivity)

public theorem expRow_sum (h : Summable a) : Summable (expRow a) :=
  (block_sum h).prod_symm.prod

public theorem expRow_value (h : Summable a) (p : ‖z‖ ≤ 1) :
    analyticSum (expRow a) z = Complex.exp (analyticSum a z) := by
  let f := fun k n : ℕ ↦ z^n*block a k n
  have F : Summable (uncurry f) := by
    apply Summable.of_norm_bounded (block_sum h).norm
    rintro ⟨k,n⟩
    simp only [uncurry,f,norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) p)
  calc
    _ = ∑' n, ∑' k, f k n := by simp only [analyticSum,expRow,f,tsum_mul_left]
    _ = ∑' k, ∑' n, f k n := F.tsum_comm
    _ = _ := by
      rw [Complex.exp_eq_exp_ℂ,← (NormedSpace.expSeries_div_hasSum_exp (analyticSum a z)).tsum_eq]
      apply tsum_congr
      intro k
      rw [← row_value h p]
      simp only [f,block,← mul_div_assoc,tsum_div_const,analyticSum]
end Phase

end
end MandelbrotArea.Periods.Susceptibility
