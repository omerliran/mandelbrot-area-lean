module

public import MandelbrotArea.SurgeryCircuitRatioDisk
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
# Jensen comparison with removable discrete exceptions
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
/-- An entire normalized multiplier may be discarded from a logarithmic upper bound. -/
public theorem discard (aF : ∀ z, AnalyticAt ℂ F z) (v : F c = 1)
    (h : Continuous U) (g : Continuous V₀)
    (q : ∀ z ∈ ball c R, ‖F z‖ * Real.exp (U z) ≤ Real.exp (V₀ z)) :
    (∫ z in ball c R, U z) ≤ ∫ z in ball c R, V₀ z := by
  refine disk_mono h g ?_
  intro t p w
  have n : F c ≠ 0 := by rw [v]; exact one_ne_zero
  have d := Distortion.mean_lower p aF n
  rw [v,norm_one,Distortion.mean,Real.one_le_exp_iff] at d
  have f : AnalyticOnNhd ℂ F (sphere c |t|) := fun z _ ↦ aF z
  let l := fun z ↦ Real.log ‖F z‖
  let m := fun z ↦ if F z = 0 then V₀ z - U z else l z
  have e : l =ᶠ[codiscreteWithin (sphere c |t|)] m := by
    filter_upwards [Distortion.away (a:=c) (R:=t) aF ⟨c,n⟩] with z b
    exact (ite_eq_right b).symm
  have b : CircleIntegrable m c t :=
    CircleIntegrable.congr_codiscreteWithin e f.meromorphicOn.circleIntegrable_log_norm
  have y : circleAverage m c t ≤ circleAverage (fun z ↦ V₀ z - U z) c t := by
    apply Real.circleAverage_mono b (g.sub h).continuousOn.circleIntegrable'
    intro z hz
    unfold m
    split
    · exact le_rfl
    next u =>
      refine le_sub_iff_add_le.mpr (Real.exp_le_exp.mp ?_)
      unfold l
      rw [Real.exp_add,Real.exp_log (norm_pos_iff.mpr u)]
      apply q
      rw [mem_sphere,abs_of_pos p] at hz
      exact mem_ball.mpr (hz.trans_lt w)
  rw [Real.circleAverage_fun_sub g.continuousOn.circleIntegrable'
    h.continuousOn.circleIntegrable',← Real.circleAverage_congr_codiscreteWithin e p.ne'] at y
  exact sub_nonneg.mp (le_trans d y)
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
