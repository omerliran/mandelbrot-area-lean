module

public import MandelbrotArea.TrapExclusion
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
# A single moving mark in the second half of the orbit

The two symmetric preimages of the mark have equal squares.
Their precritical depths leave enough time to control every
iterate up to and including the depth of the mark.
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

open Rigidity

public theorem FirstHit.late_control (h : FirstHit c n) (v : NoShort c n) (p : 0 < R)
    (s : Schottky.clear c R n) (u : Schottky.Pull c R n g) (b : g c = c)
    (l : j < n) (q : n+1 ≤ 2*(j+1)) (d : 1 ≤ 8*‖dyn c (j+1)‖)
    (a : x ∈ ball c (safe (R/4))) :
    dist (g x) (Rigidity.point g (j+1) x) ≤
      100000000000000 * bufferCost (‖critical j c‖ * ‖dyn c n‖) *
        dist x (Rigidity.point g (j+1) x) := by
  let X := Rigidity.point g (j+1) x
  let Z := Rigidity.point g j x
  let B := bufferCost (‖critical j c‖ * ‖dyn c n‖)
  let i := n-(j+1)
  have r : x ∈ ball c R := by
    rw [mem_ball,safe] at a
    rw [mem_ball]
    linarith only [p,a]
  have m : (quad x)^[i] X = 0 := (marks u l).ends _ r
  have e : Z^2+x = X := (Rigidity.point_succ g j x).symm
  have w : Z ≠ 0 := by
    intro y
    apply other s u (Nat.succ_pos j) l x r
    change X = x
    rw [← e,y]
    ring
  have t : 0 < B := one_pos.trans_le (bufferCost_one _)
  have o : TwinDisk x X Z (dist (g x) X/B) i := by
    apply twin_of_buffer (n:=n) m e _ (by omega)
    intro k f y z z'
    rw [div_le_iff₀ t,mul_comm]
    exact h.mobile p s u b l d a f y z'
  have f := o.limited w e m v s (by omega) (by
    rw [mem_ball,safe,dist_comm] at a
    linarith only [p,a])
  rw [div_le_iff₀ t] at f
  change dist (g x) X ≤ 100000000000000 * B * dist x X
  linarith only [f]

end
end MandelbrotArea.Periods.Renorm.Visits
