module

public import MandelbrotArea.SurgeryCircuitRatioRadial
public import MandelbrotArea.SurgeryCircuitRatioCircle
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
# Disk bound for a leading coefficient using two products
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitRatio
open Real (circleAverage)
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
@[expose] public def growth (f : ℂ → ℂ) (z : ℂ) := Real.log (max 1 ‖f z‖)

public lemma growth_cont (h : Continuous f) : Continuous (growth f) :=
  (continuous_const.max h.norm).log (fun _ ↦ by positivity)

public lemma exp_growth (f : ℂ → ℂ) (z : ℂ) :
    Real.exp (growth f z) = max 1 ‖f z‖ := Real.exp_log (by positivity)

public lemma growth_nonneg (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ growth f z := Real.log_nonneg (le_max_left ..)

public theorem leading_mass (p : 0 < ρ) (j : 0 < A)
    (aG : ∀ z, AnalyticAt ℂ g z) (e : ‖g a‖ = A^k)
    (q : ∀ z, f z = (z-a)^k * g z) :
    ρ^2*π*(k:ℝ)*(Real.log (ρ*A)-1/2) ≤ ∫ z in ball a ρ, growth f z := by
  have h : Continuous (growth f) := by
    have u : Continuous g := continuous_iff_continuousAt.mpr (fun z ↦ (aG z).continuousAt)
    rw [funext q]
    apply growth_cont
    fun_prop
  refine radial p j h (fun t m _ ↦ circle m j h aG e ?_)
  intro z _
  rw [exp_growth,← q]
  exact le_max_right ..

/-- Cost of a zero offset from the observation point. The assumption on U
only concerns the sizes of F and Ff, with no pointwise division by F. -/
public theorem price (p : 0 < ρ) (j : 0 < A) (b : dist c a + ρ ≤ R)
    (aG : ∀ z, AnalyticAt ℂ g z) (e : ‖g a‖ = A^k)
    (q : ∀ z, f z = (z-a)^k * g z)
    (aF : ∀ z, AnalyticAt ℂ F z) (v : F c = 1) (h : Continuous U)
    (y : ∀ z ∈ ball c R, ‖F z‖ ≤ Real.exp (U z) ∧ ‖F z * f z‖ ≤ Real.exp (U z)) :
    ρ^2*π*(k:ℝ)*(Real.log (ρ*A)-1/2) ≤ ∫ z in ball c R, U z := by
  have u : Continuous g := continuous_iff_continuousAt.mpr (fun z ↦ (aG z).continuousAt)
  have w : Continuous (growth f) := by rw [funext q]; apply growth_cont; fun_prop
  refine le_trans (leading_mass p j aG e q) (le_trans ?_ (discard aF v w h ?_))
  · apply setIntegral_mono_set
      ((w.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
        ball_subset_closedBall) (Eventually.of_forall (growth_nonneg f))
    apply Eventually.of_forall
    intro z hz
    have x := mem_ball.mp hz
    exact mem_ball.mpr (by linarith [dist_triangle_right z c a])
  intro z hz
  obtain ⟨l,m⟩ := y z hz
  rw [norm_mul] at m
  rw [exp_growth,mul_max_of_nonneg _ _ (norm_nonneg _),mul_one]
  exact max_le l m
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
