module

public import MandelbrotArea.ContactScale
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
The disk size times the logarithmic velocity at a phase contact

Lift the largest round disk about zero omitting the earlier critical
values. Its inverse branch cannot contain the critical point. This
bounds all the logarithmic velocities by the same rate.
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
open Complex (exp)
namespace Crowd
open Double
variable {h F : ℂ → ℂ} {d M : ℝ}

namespace Region
variable (s : Region a R n A)
include s

public lemma param (v : x ∈ closedBall a R) (e : critical n x = 0) (l : i < n) :
    2 * R * ‖deriv (critical n) x‖ ≤ ‖critical i x‖ * rate A := by
  have d := s.speed v e l
  rw [centerDerivative,norm_mul,norm_mul,Complex.norm_two] at d
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s.first v e).regular)
  linarith only [d]

public lemma phase (v : x ∈ closedBall a R) (e : critical n x = 0) (l : i < n) :
    R * ‖dyn x i‖ * ‖deriv (critical n) x‖ ≤
      2 * rate A * ‖critical i x‖ * ‖dyn x n‖ := by
  have m := s.first v e
  obtain ⟨j,b⟩ := nearest x n (show 0 < n by omega)
  have q : Isolated x n ‖critical j x‖ :=
    ⟨norm_pos_iff.mpr (m.earlier j b.1),fun k hk ↦ by
      simpa only [m.hit,dist_zero_right] using b.2 k hk⟩
  obtain ⟨g,w⟩ := q.pull l.le
  have k := w.quarter l
  rw [w.origin m.regular l.le,orbitRadius,div_le_iff₀ (norm_pos_iff.mpr m.regular)] at k
  linarith only [mul_le_mul_of_nonneg_left k (rate_pos s.size).le,
    mul_le_mul_of_nonneg_right (s.param v e b.1) (norm_nonneg (dyn x i))]

public lemma crossing (v : x ∈ closedBall a R) (l : i < n)
    (u : Pull a (2*R) (n-i) F) (b : F x = critical i x) :
    R * ‖deriv (critical i) x - deriv F x‖ ≤ 2 * rate A * ‖critical i x‖ := by
  have sub : ball x R ⊆ ball a (2*R) := ball_subset_ball' (by linarith [mem_closedBall.mp v])
  have p : Pull x R (n-i) F := ⟨u.ana.mono sub,fun _ q ↦ u.ends _ (sub q)⟩
  have y := Nat.add_sub_of_le l.le
  have e : critical n x = 0 := by
    have q := u.ends _ (s.inner v)
    rw [b,stage,y] at q
    exact q
  have t := congrArg norm (p.crossing_at (k:=i) s.pos b (by rw [y]; exact s.free x (s.inner v)))
  rw [y,norm_mul,norm_mul] at t
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s.first v e).regular)
  linarith only [s.phase v e l,congrArg (R * ·) t]

end Region

end Crowd

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
