module

public import MandelbrotArea.SurgeryJetCutReturn
public import MandelbrotArea.CubicCycles
public import MandelbrotArea.SurgeryCircuitPhase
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
# The integrated logarithmic cost of complete cycles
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
/-- The positive logarithm of the spatial derivative at the critical value,
viewed as a function of the parameter. -/
@[expose] public def expense (n : ℕ) := growth (fun z ↦ dyn z n)

public lemma expense_cont (n : ℕ) : Continuous (expense n) :=
  growth_cont (continuous_iff_continuousAt.mpr fun z ↦ (dyn_analytic z n).continuousAt)

public lemma expense_integrable (n : ℕ) (x : ℂ) (R : ℝ) :
    IntegrableOn (expense n) (ball x R) :=
  ((expense_cont n).continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set
    ball_subset_closedBall

public theorem lower (H : ↑components) (p : 0 < R) (n : ℕ) :
    R^2*π*(n:ℝ)*(Real.log (R*jac H)-1/2) ≤
      ∫ z in ball (central H).val R, expense (period H*n) z := by
  obtain ⟨g,a,w,b⟩ := full_cycles H n
  exact leading_mass p (jac_pos H) a b w

public theorem price (H : ↑components) (p : 0 < R) (n : ℕ)
    (u : dist x (central H).val ≤ R) :
    R^2*π*(n:ℝ)*(Real.log (R*jac H)-1/2) ≤
      ∫ z in ball x (2*R), expense (period H*n) z := by
  refine (lower H p n).trans (setIntegral_mono_set (expense_integrable ..)
    (Eventually.of_forall (growth_nonneg _)) ?_)
  refine Eventually.of_forall fun z m ↦ ?_
  have h := mem_ball.mp m
  apply mem_ball.mpr
  linarith [dist_triangle_right z x (central H).val]
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
