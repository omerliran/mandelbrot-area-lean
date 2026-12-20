module

public import MandelbrotArea.SurgeryRootFloorParameterFloor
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
# Upper bounds for the critical orbit on a smaller disk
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

public lemma half_disk (p : 0 < R) (l : 1 ≤ L) (t : 1 ≤ T) :
    R/(64*L*T) < R/(32*L*T) ∧ R/(32*L*T) ≤ R/4 := by
  have v := one_le_mul_of_one_le_of_one_le l t
  exact ⟨div_lt_div_of_pos_left p (by linarith only [v]) (by linarith only [v]),
    div_le_div_of_nonneg_left p.le (by norm_num) (by linarith only [v])⟩

public lemma upper_value (p : 0 < R) (q : 0 < r) (l : 1 ≤ L) (t : 1 ≤ T)
    (h : ∀ a ∈ closedBall c R, r/L ≤ ‖critical i a‖)
    (s : ‖critical i c‖ ≤ T*r)
    (g : a ∈ closedBall c (R/(64*L*T))) :
    ‖critical i a‖ ≤ 2*T*r := by
  let F := fun x ↦ (critical i x)⁻¹
  have v := one_pos.trans_le l
  have u := one_pos.trans_le t
  have E (x) (X : x ∈ closedBall c R) := (div_pos q v).trans_le (h _ X)
  have U : ball c (R/2) ⊆ closedBall c R :=
    (ball_subset_ball (half_le_self p.le)).trans ball_subset_closedBall
  have H : AnalyticOnNhd ℂ F (ball c (R/2)) :=
    fun x X ↦ ((critical_entire i).analyticAt x).inv (norm_pos_iff.mp (E _ (U X)))
  have D (x) (X : x ∈ ball c (R/2)) : ‖F x‖ < 2*L/r := by
    have W := one_div_le_one_div_of_le (div_pos q v) (h _ (U X))
    rw [div_div_eq_mul_div,one_mul,one_div] at W
    rw [show F x = (critical i x)⁻¹ from rfl,norm_inv]
    exact W.trans_lt (div_lt_div_of_pos_right (by linarith only [v]) q)
  have M := half_disk p l t
  have A := closedBall_subset_ball M.1 g
  have I := E a (U (ball_subset_ball (M.2.trans (by linarith only [p])) A))
  have J := E _ (mem_closedBall_self p.le)
  have Y : ‖F a-F c‖ ≤ 1/(2*T*r) :=
    (local_variation p H D M.2 A).le.trans_eq (by field_simp; ring)
  have G := (norm_sub_norm_le (F c) (F a)).trans ((norm_sub_rev ..).le.trans Y)
  unfold F at G
  rw [norm_inv,norm_inv,← one_div,← one_div] at G
  have Q : 1/(T*r) = 2*(1/(2*T*r)) := by field_simp
  exact le_of_one_div_le_one_div (by positivity)
    (by linarith only [G,Q,one_div_le_one_div_of_le J s])

end
end MandelbrotArea.Periods.Surgery.RootFloor
