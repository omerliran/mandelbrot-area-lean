module

public import MandelbrotArea.PerturbSampled
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
# Conjugacy with the first return to the sampled postcritical set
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

public lemma post_step (h : x ∈ closure attracting) (i : ℕ) :
    scaledMap H (A.transform x) 1 (A.post x i e) = A.post x (i+1) e := by
  rw [A.transported h,A.transported h,iterate_sample (A.unit_scale h),Nat.add_comm]

public lemma graph_step (h : x ∈ closure attracting) :
    MapsTo (fun z : ℂ × ℂ ↦ (quad x z.1,scaledMap H (A.transform x) 1 z.2))
      (A.orbitGraph x e) (A.orbitGraph x e) := by
  apply MapsTo.closure
  · rintro _ ⟨i,rfl⟩
    refine ⟨i+1,?_⟩
    exact Prod.ext (iterate_succ_apply' _ _ _) (A.post_step h i).symm
  exact (show Continuous (quad x) by unfold quad;fun_prop).comp continuous_fst |>.prodMk
    ((continuous_iff_continuousAt.mpr fun z ↦
      (iterate_analytic H (A.unit_scale h) 1 z).continuousAt).comp continuous_snd)

public lemma copy_zero (h : x ∈ closure attracting) {z : orbitClosure x} (p : z.val = 0) :
    (A.orbitCopy h z).val = 0 := by
  have m := ((A.orbit_distort A.radius h (A.copy_spec h z) (A.orbit_base x e 0)).iff A.radius).mp p
  exact (mul_eq_zero.mp m).resolve_left (A.unit_scale h)

public theorem conjugacy (h : x ∈ closure attracting) {z w : orbitClosure x}
    (p : quad x z.val = w.val) :
    (quad (A.transform x))^[period H] (A.orbitCopy h z).val = (A.orbitCopy h w).val := by
  have d := A.unit_scale h
  have m := ((A.orbit_distort A.radius h
    (A.graph_step h (A.copy_spec h z)) (A.copy_spec h w)).iff A.radius).mp p
  change scaledMap H (A.transform x) 1 (phase H (A.transform x) (A.orbitCopy h z).val) =
    Shape.scale H (A.transform x) * (A.orbitCopy h w).val at m
  rw [iterate_phase d,mul_one] at m
  exact mul_left_cancel₀ d m

public lemma earliest (h : x ∈ closure attracting) (i : ℕ) (p : 0 < i)
    (m : (quad (A.transform x))^[i] 0 ∈ returns H (A.transform x)) :
    period H ≤ i := by
  have d : ∀ z ∈ returns H (A.transform x), ‖Shape.scale H (A.transform x) * z‖ ≤ 4 := by
    refine closure_minimal (t:={z | ‖Shape.scale H (A.transform x) * z‖ ≤ 4}) ?_
      (isClosed_le (continuous_const.mul continuous_id).norm continuous_const)
    rintro _ ⟨j,rfl⟩
    exact (A.transforms h).2 j
  exact Nat.le_of_dvd p (Classical.byContradiction fun v ↦
    (A.missed h i v).not_ge ((d _ m).trans (by norm_num)))

end Model

end
end MandelbrotArea.Periods.Perturbation
