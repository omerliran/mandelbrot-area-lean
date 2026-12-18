module

public import MandelbrotArea.TwoMovingTargets
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The gap to all earlier periods from two return marks

Over an open parameter disk missing all shorter centers, continue
the inverse orbit from the superattracting center. The critical
value and the moving preimage cross at the center.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

public theorem FirstHit.two_marks (h : FirstHit c n)
    (p : 0 < R) (s : Schottky.clear c R n) (l : j < n) (m : i < n)
    (d : critical (i+1) c ≠ critical (j+1) c) :
    R * ‖centerDerivative c n‖ ≤
      4224 * (‖critical j c‖ * ‖dyn c n‖)^2 *
        (|Real.log (‖critical j c‖^2 /
          dist (critical (j+1) c) (critical (i+1) c))| + 12) := by
  obtain ⟨g,u,b⟩ := Schottky.moving s le_rfl ((critical_eq _ _).symm.trans h.hit) p
  let X := Rigidity.point g (j+1)
  let Y := Rigidity.point g (i+1)
  have x := Rigidity.marks u l
  have y := Rigidity.marks u m
  have e : X c = critical (j+1) c := Rigidity.meet b _
  have f : Y c = critical (i+1) c := Rigidity.meet b _
  have w := Graphs.slope p u.ana b (X:=X) (Y:=Y) x.ana y.ana
    (y.distinct x s (Nat.sub_le _ _) (Nat.sub_le _ _) p (by
      change Y c ≠ X c
      rwa [f,e]))
    (fun t v ↦ (Rigidity.other s u (Nat.succ_pos j) l t v).symm)
    (fun t v ↦ (Rigidity.other s u (Nat.succ_pos i) m t v).symm)
    (Rigidity.marks_apart s u (Nat.succ_pos j) l)
    (Rigidity.marks_apart s u (Nat.succ_pos i) m)
  rw [e,f,return_offset,dist_comm (critical (i+1) c)] at w
  have t := u.crossing (k:=0) p b (by simpa using s)
  simp only [Nat.zero_add,critical,deriv_id,show dyn c 0 = 1 from rfl,one_mul] at t
  rw [centerDerivative,t,norm_mul,norm_mul,norm_mul,Complex.norm_two]
  linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg ‖dyn c n‖)]

end
end MandelbrotArea.Periods.Renorm.Visits
