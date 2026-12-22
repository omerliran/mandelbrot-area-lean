module

public import MandelbrotArea.SurgeryJetCutLocal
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
# Logarithmic growth on every smaller concentric disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace JetCut
open Real (circleAverage)
open CircuitJet
open RadialSum.LogMean.Variance (monomial)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public lemma log_inside (a : ∀ y, AnalyticAt ℂ f y) (p : 0 < R)
    (v : f c ≠ 0) (h : Continuous U) (q : s < 1)
    (b : ∀ z ∈ ball c R, ‖f z‖^2 ≤ ‖f c‖^2 * Real.exp (U z) ∧ 0 ≤ U z)
    (d : (∫ z in ball c R, U z) ≤ R^2*π*L)
    (m : dist x c ≤ s*R) (j : f x ≠ 0) :
    Real.log (‖f x‖^2/‖f c‖^2) ≤ L/(1-s)^2 := by
  have t := sub_pos.mpr q
  have w : ball x ((1-s)*R) ⊆ ball c R := by
    intro z e
    rw [mem_ball] at e ⊢
    linarith [dist_triangle z x c]
  have y := log_point a (mul_pos t p) v j h (fun z e ↦ (b z (w e)).1)
  have k := (h.continuousOn.integrableOn_compact (isCompact_closedBall c R)
    (μ:=volume)).mono_set ball_subset_closedBall
  have z := y.trans ((setIntegral_mono_set k
    ((ae_restrict_mem measurableSet_ball).mono fun _ u ↦ (b _ u).2) w.eventuallyLE).trans d)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<R^2*π by positivity)
  convert z using 1
  ring
end JetCut

end
end MandelbrotArea.Periods.Surgery
