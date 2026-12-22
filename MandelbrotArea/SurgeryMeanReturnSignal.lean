module

public import MandelbrotArea.SurgeryMeanReturnBill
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
# A first derivative criterion with a fixed mean threshold
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- One value, one parameter derivative and one area mean. -/
@[expose] public def Signal (x : ℂ) (R : ℝ) (n : ℕ) :=
  1/4096 ≤ ‖dyn x n‖ ∧
  108 * ‖dyn x n‖ < R * ‖deriv (fun z ↦ dyn z n) x‖ ∧
  (∫ z in ball x R, expense n z) ≤ R^2*π*6

public theorem Signal.zero (h : Signal x R n) (p : 0 < R) :
    ∃ a ∈ ball x R, dyn a n = 0 := by
  obtain ⟨v,j,u⟩ := h
  have d : Differentiable ℂ (fun z ↦ dyn z n) := fun z ↦ (dyn_analytic z n).differentiableAt
  have l : (∫ z in ball x R, 2*(12+expense n z)) ≤ R^2*π*36 := by
    have b : IntegrableOn (fun _ : ℂ ↦ (12:ℝ)) (ball x R) := integrableOn_const
    rw [integral_const_mul,integral_add b (expense_integrable ..),integral_fixed x p]
    linarith
  refine JetCut.detects (U:=fun z ↦ 2*(12+expense n z)) (i:=0) d p (continuous_const.mul (continuous_const.add (expense_cont n)))
    (fun z _ ↦ majorant v z) l ?_
  unfold spike
  rw [first (d x) p]
  norm_num
  exact (lt_div_iff₀ (by linarith : 0 < ‖dyn x n‖)).mpr j

public theorem Signal.find_component (h : Signal x R n) (p : 0 < R)
    (d : dist c x ≤ B * R) (b : Budget x R n K) :
    ∃ H : ↑components, dist (central H).val x < R ∧
      score c H ≤ ((B+1)*Real.exp (K+1/2))^2 := by
  obtain ⟨a,w,e⟩ := h.zero p
  obtain ⟨H,rfl,v⟩ := score_of_zero p d b e (mem_ball.mp w).le
  exact ⟨H,mem_ball.mp w,v⟩
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
