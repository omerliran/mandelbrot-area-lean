module

public import MandelbrotArea.PerturbCopy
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
# Total area error over the component bijection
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

public lemma area_eq (U : ↑components) :
    A.area e U = jac H ^ 2 / 4 * volume.real (A.copy U).val := by
  rw [Atlas.area,A.region,project_volume H (component_open (A.copy U).property).measurableSet]

public lemma base_area (U : ↑components) : A.area 0 U = volume.real U.val := by
  rw [Atlas.area,Atlas.part,A.source]

@[expose] public def error (U : ↑components) :=
  |jac H ^ 2 / 4 * volume.real (A.copy U).val - volume.real U.val|

public theorem variation : Summable A.error ∧ ∑' U, A.error U ≤ 64*π*‖e‖ := by
  have b := A.component_error A.radius
  have t := ((A.area_bound A.radius).1.sub (A.area_bound (by norm_num : ‖(0:ℂ)‖ < 1)).1).abs
  simp only [A.area_eq,A.base_area,allowance_eq] at b
  refine ⟨?_,b.trans_eq (by ring)⟩
  change Summable (fun U ↦ |A.area e U - A.area 0 U|) at t
  simp only [A.area_eq,A.base_area] at t
  exact t

public theorem exists_model (p : 0 < r) (v : r < 1) (u : Step H 128 (r/8))
    (j : Step H 4 (1/4)) : Nonempty (Model H (bend H r) r) := by
  obtain ⟨B⟩ := (deformation p u).atlas (bend_zero _ _)
  have l : ‖(r:ℂ)‖ < 1 := by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  exact ⟨⟨B,l,bend_end H p,⟨_,u⟩,j⟩⟩

public theorem sufficient (p : 0 < r) (v : r < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R → B ≤ R*jac H →
      ∃ M : Model H (bend H r) r, Summable M.error ∧ ∑' U, M.error U ≤ 64*π*r := by
  obtain ⟨B,l,h⟩ := Shape.step (by positivity : 0 < r/8) (by norm_num : (0:ℝ) < 128)
  obtain ⟨C,_,g⟩ := Shape.step (by norm_num : 0 < (1:ℝ)/4) (by norm_num : (0:ℝ) < 4)
  refine ⟨max B C,l.trans_le (le_max_left _ _),?_⟩
  intro H R w m
  obtain ⟨X⟩ := exists_model p v (h w (max_le_iff.mp m).1) (g w (max_le_iff.mp m).2)
  refine ⟨X,X.variation.1,?_⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p] using X.variation.2

end Model

end
end MandelbrotArea.Periods.Perturbation
