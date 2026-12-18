module

public import MandelbrotArea.LevelUniqueness
public import MandelbrotArea.TransportSlope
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
Each earlier preimage much closer than all orbit marks stays close on a fixed parameter disk.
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
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Preimages
variable {h F : ℂ → ℂ} {d M T : ℝ}

public lemma stays_small (o : 0 < R) (v : Peers.Avoids F a R)
    (q : 100*‖F a‖ ≤ 1) (b : x ∈ closedBall a (safe R/1024)) :
    16*‖F x‖ ≤ 1 := by
  have w : x ∈ ball a (safe R) := closedBall_subset_ball
    (by linarith only [safe_pos o] : safe R/1024 < safe R) b
  have k (z) (h : z ∈ ball a (safe R)) : ‖F z‖ ≤ 3 :=
    (omitted_bound v.ana o v.zero v.one le_rfl (by linarith only [q]) h).trans_eq (by norm_num)
  have t := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (v.ana.mono (safe_sub o)).differentiableOn
    (show MapsTo F (ball a (safe R)) (closedBall (F a) 6) by
      intro z hz
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith only [k z hz,q])) w
  rw [div_mul_eq_mul_div,le_div_iff₀ (safe_pos o)] at t
  have r : dist (F x) (F a) ≤ 1/64 := by
    apply le_of_mul_le_mul_right _ (safe_pos o)
    linarith only [mem_closedBall.mp b,t,safe_pos o]
  rw [dist_eq_norm] at r
  linarith only [q,r,norm_sub_norm_le (F x) (F a)]

public lemma distinct (s : Anchor a R n g) (w : i < n) (v : Pull a R i Y)
    (t : x ∈ ball a R) : Y x ≠ g x := by
  intro q
  exact depth_lt s.free t w le_rfl (v.ends _ t) (by rw [q]; exact s.pull.ends _ t)

public theorem tiny (s : Anchor a R n g) (w : i < n) (v : Pull a R i Y)
    (u : j < n) (e : 100*dist (Y a) a ≤ ‖critical j a‖^2)
    (b : x ∈ closedBall a (safe R/1024)) :
    16*‖Y x-g x‖ ≤ ‖g x-Rigidity.point g (j+1) x‖ := by
  let Z := Rigidity.point g (j+1)
  have h := Rigidity.marks s.pull (i:=j+1) u
  have f (z) (t : z ∈ ball a R) : Z z ≠ g z := (marks_apart s.free s.pull
    (Nat.succ_pos j) u z t).symm
  have y : Y a ≠ Z a := by
    rw [show Z a = critical (j+1) a from Rigidity.meet s.base _]
    intro r
    rw [r,dist_comm,return_offset] at e
    linarith only [e,sq_pos_of_pos (norm_pos_iff.mpr (s.first j u))]
  have q := Peers.avoids v.ana s.pull.ana h.ana f (fun _ t ↦ distinct s w v t)
    (v.distinct h s.free w.le (Nat.sub_le _ _) s.pos y)
  have d := stays_small s.pos q (by
    rw [Graphs.relative,norm_div,← mul_div_assoc,div_le_iff₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr (f _ (mem_ball_self s.pos)))),one_mul,
      s.base,← dist_eq_norm,← dist_eq_norm,dist_comm (Z a),
      show Z a = critical (j+1) a from Rigidity.meet s.base _,return_offset]
    exact e) b
  have p : x ∈ ball a R := safe_sub s.pos (closedBall_subset_ball
    (by linarith only [safe_pos s.pos] : safe R/1024 < safe R) b)
  rw [Graphs.relative,norm_div,← mul_div_assoc,div_le_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr (f x p))),one_mul,norm_sub_rev (Z x)] at d
  exact d

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
