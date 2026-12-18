module

public import MandelbrotArea.PerturbBarrier
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The dynamical derivative at the scaled endpoint
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

namespace Model
variable (A : Model H T e)

open Atlas

public lemma core_eq (h : x ∈ closure attracting) (t : period H*(n+1) = m+1) :
    coreMap (T e) (A.trace x e) n = fun z ↦ Shape.scale H (A.transform x) *
      (quad (A.transform x))^[m] (z / Shape.scale H (A.transform x)^2 + A.transform x) := by
  funext z
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  rw [core_sq,A.finish,scaled_iterate (A.unit_scale h),scaledMap,t,iterate_succ_apply,
    ← div_pow]
  rfl

public lemma coefficient_end (h : x ∈ closure attracting) (t : period H*(n+1) = m+1) :
    A.coefficient x n e = dyn (A.transform x) m / Shape.scale H (A.transform x) := by
  let D := Shape.scale H (A.transform x)
  let y := A.transform x
  have z : D ≠ 0 := A.unit_scale h
  have d := (((state y y m).2).comp_of_eq (0:ℂ)
    (((hasDerivAt_id' (0:ℂ)).div_const (D^2)).add_const y) (by simp)).const_mul D
  rw [Atlas.coefficient,A.core_eq h t]
  refine (d.congr_deriv ?_).deriv
  change D * (_ * (1 / D ^ 2)) = _ / D
  unfold dyn
  change D * ((orbit y y m).2 * (1 / D ^ 2)) = (orbit y y m).2 / D
  field_simp

public theorem strength_end (h : x ∈ closure attracting) (t : period H*(n+1) = m+1) :
    A.strength x n e = ‖(quad (A.transform x))^[m+1] 0‖ * ‖dyn (A.transform x) m‖ := by
  have d := norm_ne_zero_iff.mpr (A.unit_scale h)
  rw [strength,A.post_val h,A.coefficient_end h t,t,norm_mul,norm_div]
  field_simp

end Model
namespace Atlas
variable (A : Atlas T)

public lemma strength_start (h : x ∈ closure attracting) (n : ℕ) :
    A.strength x n 0 = ‖(quad x)^[n+1] 0‖ * ‖dyn x n‖ := by
  rw [strength,A.post_start h,A.coefficient_zero h,(state x x n).2.deriv]
  rfl

end Atlas

end
end MandelbrotArea.Periods.Perturbation
