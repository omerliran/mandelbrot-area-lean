module

public import MandelbrotArea.SurgeryRootFloorShiftedRatio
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

/-!
# A relative error bound independent of the length of a matched segment
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

/-- Duration starts at the first point after each visit. The matched
segment can run past k if the second starting index is later. -/
public theorem matched_ratios (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c → Shielded c k B → j ≤ k →
      η ≤ ‖dyn c (j+1)‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      dist (critical i c) (critical j c) ≤ δ*‖critical k c‖ →
      ∀ h : ℕ, h+(j+1) ≤ k →
        ‖dyn c (i+1) / dyn c (h+(i+1)) - dyn c (j+1) / dyn c (h+(j+1))‖ ≤
          ε*‖dyn c (j+1) / dyn c (h+(j+1))‖ := by
  obtain ⟨A,a,H⟩ := source b
  have F := one_pos.trans_le a
  have S := one_pos.trans_le t
  let ν := min (1/256) (ε/6144)
  have p : 0 < ν := by unfold ν; positivity
  have w : 256*ν ≤ 1 := by linarith only [show ν ≤ 1/256 from min_le_left _ _]
  refine ⟨ν*η/(16*T*A),by positivity,?_⟩
  intro c k i j s f l u v z h L
  have Ω := H s f (le_refl _)
  have P := Ω.pos
  have y : ‖Moment.point c k j‖ ≤ T := by
    rw [Moment.point,norm_div,div_le_iff₀ P]
    exact v
  obtain ⟨x,U,M⟩ := lift_point t a p (by linarith only [w,p]) Ω l u y
    ((div_le_iff₀ P).mpr z)
  have q : (quad c)^[j+1] x = critical (i+1) c := by
    rw [iterate_succ_apply',M]
    rfl
  apply (shifted_ratio Ω p w U q L).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [show ν ≤ ε/6144 from min_le_right _ _]) (norm_nonneg _)

end
end MandelbrotArea.Periods.Surgery.RootFloor
