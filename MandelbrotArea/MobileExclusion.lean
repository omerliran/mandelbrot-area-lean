module

public import MandelbrotArea.OmittedTransfer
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
# The dynamical exclusion radius at nearby parameters

Continue every potential obstruction from the displaced parameter
back to the center, then compare the same ratio there.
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

@[expose] public def bufferCost (t : ℝ) := 3 * (1+128*t^2)^2

public lemma bufferCost_one (t : ℝ) : 1 ≤ bufferCost t := by
  have e := pow_le_pow_left₀ zero_le_one
    (show 1 ≤ 1+128*t^2 by linarith [sq_nonneg t]) 2
  unfold bufferCost
  linarith only [e]

public lemma FirstHit.mobile (h : FirstHit c n) (p : 0 < R)
    (s : Schottky.clear c R n) (u : Schottky.Pull c R n g)
    (b : g c = c) (l : j < n) (d : 1 ≤ 8*‖dyn c (j+1)‖)
    (a : x ∈ ball c (safe (R/4)))
    (i : n-(j+1) < k) (m : k ≤ n) (y : (quad x)^[k] z = 0) :
    dist (g x) (Rigidity.point g (j+1) x) ≤ bufferCost (‖critical j c‖ * ‖dyn c n‖) *
      dist z (Rigidity.point g (j+1) x) := by
  have v : 0 < R/4 := by positivity
  have f := mem_ball.mp (safe_sub v a)
  have o : ball x (R/2) ⊆ ball c R := ball_subset_ball' (by linarith)
  have r : ball c (R/4) ⊆ ball x (R/2) :=
    ball_subset_ball' (by rw [dist_comm]; linarith)
  obtain ⟨Y,t,w⟩ := Schottky.moving (n:=n) (a:=x) (r:=R/2)
    (fun _ h ↦ s _ (o h)) m y (by positivity)
  have U : Schottky.Pull c (R/4) n g :=
    ⟨u.ana.mono (r.trans o),fun _ h ↦ u.ends _ (o (r h))⟩
  have V : Schottky.Pull c (R/4) k Y :=
    ⟨t.ana.mono r,fun _ h ↦ t.ends _ (r h)⟩
  rw [← w]
  apply precritical_transfer v (fun _ h ↦ s _ (o (r h))) U (marks U l) V i m
    (by linarith [sq_nonneg (‖critical j c‖ * ‖dyn c n‖)]) _ a
  rw [meet b,b,return_offset]
  have j' := h.mark_excludes l i m (V.ends c (mem_ball_self v)) d
  linarith only [mul_le_mul_of_nonneg_left j' (sq_nonneg ‖critical j c‖),
    dist_nonneg (x:=Y c) (y:=critical (j+1) c)]

end
end MandelbrotArea.Periods.Renorm.Visits
