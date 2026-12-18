module

public import MandelbrotArea.PeerMotion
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
The normalized displacement has slope J divided by twice the squared scaled return.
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
namespace Peers
variable {h F : ℂ → ℂ} {d M T : ℝ}

namespace Motion
variable (s : Motion a R n j g L)
include s

public lemma slope :
    ‖centerDerivative a n‖ = 2 * (Real.exp L)^2 * ‖deriv (shift g j) a‖ := by
  have y := mem_ball_self (x:=a) s.pos
  have k := (s.pull.ana a y).differentiableAt.hasDerivAt
  have f := ((s.marked s.index).ana a y).differentiableAt.hasDerivAt.fun_sub k
  have m := sub_ne_zero.mpr (s.apart s.index a y).symm
  have r : deriv (shift g j) a = (1-deriv g a)/(mark g j a - a) := by
    unfold shift Graphs.relative
    rw [(((hasDerivAt_id a).fun_sub k).fun_div f m).deriv,s.base,id_eq,sub_self,
      zero_mul,sub_zero,sq,← div_div]
    rw [s.base] at m
    rw [mul_div_cancel_right₀ _ m]
  have p := norm_pos_iff.mpr (s.first.earlier _ s.index)
  have w := s.pull.crossing (k:=0) s.pos s.base (by simpa using s.free)
  simp only [Nat.zero_add,critical,deriv_id,show dyn a 0 = 1 from rfl,one_mul] at w
  rw [centerDerivative,w,r,norm_div,← dist_eq_norm (mark g j a) a,dist_comm (mark g j a),s.offset,
    norm_mul,norm_mul,norm_mul,Complex.norm_two,← s.value]
  field_simp

public lemma nonzero : deriv (shift g j) a ≠ 0 := by
  intro e
  have q := s.slope
  rw [e,norm_zero,mul_zero] at q
  exact centerDerivative_ne s.first.hit s.first.earlier (norm_eq_zero.mp q)

public lemma initial : shift g j a = 0 := by simp [shift,Graphs.relative,s.base]

public lemma returns (y : x ∈ ball a R) (e : shift g j x = 0) : critical n x = 0 := by
  have k : x = g x := sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right
    (sub_ne_zero.mpr (s.apart s.index x y).symm))
  rw [critical_eq]
  exact (congrArg ((quad x)^[n]) k).trans (s.pull.ends _ y)

public lemma shrink (p : 0 < d) (m : outer d ≤ safe R)
    (h : ∀ y ∈ ball a d, critical n y = 0 → y = a)
    (q : d*‖centerDerivative a n‖ ≤ Real.exp (L/8)) (t : x ∈ ball a (2*d)) :
    ‖shift g j x‖ ≤ Real.exp (-3/2*L) := by
  have l : 0 < L := by linarith only [s.large]
  have u := (ball_subset_ball (x:=a) m).trans (safe_sub s.pos)
  have k : ball a d ⊆ ball a R := (ball_subset_ball (by linarith only [p,outer_le p])).trans u
  refine propagate p l (s.analytic.mono u) s.initial
    (fun _ v w ↦ h _ v (s.returns (k v) w)) (fun _ v ↦ s.bounded (ball_subset_ball m v))
    s.nonzero ?_ t
  rw [s.slope] at q
  apply le_of_mul_le_mul_left _ (show 0 < 2*(Real.exp L)^2 by positivity)
  rw [show 2*(Real.exp L)^2 * Real.exp (-15/8*L) = 2*Real.exp (L/8) by
    rw [sq,mul_assoc 2,← Real.exp_add,← Real.exp_add]
    congr 2
    ring]
  linarith only [q,Real.exp_pos (L/8)]
end Motion

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
