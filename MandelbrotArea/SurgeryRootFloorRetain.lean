module

public import MandelbrotArea.SurgeryRootFloorDirection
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
# An inverse image with both a displacement and a remainder estimate
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

variable {g X Y : ℂ} {E T : ℝ} {F : ℂ → ℂ}

/-- The two displacement bounds hold at the same inverse image,
with no globally specified inverse branch. -/
public theorem retain (h : AnalyticOnNhd ℂ F (closedBall c R)) (p : 0 < E) (t : 0 < B)
    (v : ∀ z ∈ ball c R, deriv F z ≠ 0 ∧ ‖(deriv F z)⁻¹‖ < B ∧ ‖(deriv F z)⁻¹-g‖ < E)
    (s : dist x c + 2*B*dist (F x) y < R) :
    ∃ w, F w = y ∧ dist w x ≤ 2*B*dist (F x) y ∧
      ‖w-x-g*(y-F x)‖ ≤ 2*E*dist (F x) y := by
  let P := fun z ↦ z-g*F z
  let Q := fun z ↦ E*dist z x + B*dist (P z) (P x) + 2*B*E*dist (F z) y
  have f := h.continuousOn
  have r : ContinuousOn P (closedBall c R) :=
    continuousOn_id.sub (continuousOn_const.mul f)
  have j : ContinuousOn Q (closedBall c R) :=
    by
      simp only [Q,dist_eq_norm]
      exact ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const).norm).add
        (continuousOn_const.mul (r.sub continuousOn_const).norm)).add
        (continuousOn_const.mul (f.sub continuousOn_const).norm)
  have X : dist x c < R :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) dist_nonneg)).trans_lt s
  obtain ⟨w,W,M⟩ := (isCompact_closedBall _ _).exists_isMinOn
    ⟨x,mem_closedBall.mpr X.le⟩ j
  have q : Q w ≤ 2*B*E*dist (F x) y := by
    simpa only [Q,dist_self,mul_zero,zero_add] using (show Q w ≤ Q x from M (mem_closedBall.mpr X.le))
  unfold Q at q
  have D := mul_nonneg (show 0 ≤ 2*B*E by positivity) (dist_nonneg (x:=F w) (y:=y))
  have U : dist w x ≤ 2*B*dist (F x) y := by
    apply le_of_mul_le_mul_left _ p
    linarith only [q,D,mul_nonneg t.le (dist_nonneg (x:=P w) (y:=P x))]
  have V : w ∈ ball c R := mem_ball.mpr (by linarith only [U,s,dist_triangle w x c])
  have Y : F w = y := by
    by_contra N
    obtain ⟨a,b,d⟩ := v w V
    obtain ⟨z,Z,L,J,H⟩ := toward (h _ W) a b d V N
    have m : Q w ≤ Q z := M (ball_subset_closedBall Z)
    unfold Q at m
    change dist (P z) (P w) < E*dist (F z) (F w) at H
    linarith only [m,congrArg ((2*B*E) * ·) L,
      mul_lt_mul_of_pos_left ((dist_triangle z w x).trans_lt
        (add_lt_add_left J (dist w x))) p,
      mul_lt_mul_of_pos_left ((dist_triangle (P z) (P w) (P x)).trans_lt
        (add_lt_add_left H (dist (P w) (P x)))) t]
  refine ⟨w,Y,U,?_⟩
  have T : w-x-g*(y-F x) = P w-P x := by unfold P;rw [Y];ring
  rw [T,← dist_eq_norm]
  apply le_of_mul_le_mul_left _ t
  linarith only [q,D,mul_nonneg p.le (dist_nonneg (x:=w) (y:=x))]

end
end MandelbrotArea.Periods.Surgery.RootFloor
