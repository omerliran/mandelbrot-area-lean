module

public import MandelbrotArea.DoubleLog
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
Comparing the critical value with the moving orbit

The logarithm of each ratio is regular on the entire disk. Its level
contacts give the same center on the chosen branch.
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

open LevelLog Schottky
open Complex (exp)
namespace Double
variable {h F : ℂ → ℂ} {d M : ℝ}

public structure Mark (a : ℂ) (R : ℝ) (g h : ℂ → ℂ) (i : ℕ) : Prop where
  ana : AnalyticOnNhd ℂ h (ball a (2*R))
  trace : ∀ x ∈ ball a (2*R), (g x - Rigidity.point g (i+1) x)*(exp (h x)-1) = x-g x

namespace Setting
variable (s : Setting a R n g)
include s

public lemma mark (l : i < n) : ∃ h, Mark a R g h i := by
  let Y := Rigidity.point g (i+1)
  have w (x) (b : x ∈ ball a (2*R)) : g x - Y x ≠ 0 :=
    sub_ne_zero.mpr (marks_apart s.free s.pull (Nat.succ_pos i) l x b)
  have aY := (Rigidity.marks s.pull (show i+1 ≤ n from l)).ana
  let V := fun x ↦ (x-Y x)/(g x-Y x)
  have A : AnalyticOnNhd ℂ V (ball a (2*R)) := fun x b ↦
    (analyticAt_id.sub (aY x b)).div ((s.pull.ana x b).sub (aY x b)) (w x b)
  obtain ⟨h,u,_,e⟩ := A.exists_log (fun x b ↦ div_ne_zero
    (sub_ne_zero.mpr (Rigidity.other s.free s.pull (Nat.succ_pos i) l x b).symm) (w x b))
  refine ⟨h,u,fun x b ↦ ?_⟩
  rw [← e x b,mul_sub,mul_one]
  exact (congrArg (· - (g x-Y x)) (mul_div_cancel₀ (x-Y x) (w x b))).trans
    (sub_sub_sub_cancel_right _ _ _)

public lemma level_iff (l : i < n) (m : Mark a R g h i) (v : x ∈ ball a (2*R)) :
    exp (h x) = 1 ↔ g x = x := by
  have b := m.trace x v
  have k : g x - Rigidity.point g (i+1) x ≠ 0 :=
    sub_ne_zero.mpr (marks_apart s.free s.pull (Nat.succ_pos i) l x v)
  rw [← sub_eq_zero,← mul_eq_zero_iff_left k,b,sub_eq_zero,eq_comm]

public lemma mark_slope (l : i < n) (m : Mark a R g h i) (v : x ∈ ball a (2*R))
    (e : exp (h x) = 1) : ‖critical i x‖^2 * ‖deriv h x‖ = ‖1-deriv g x‖ := by
  have e₀ := (s.level_iff l m v).mp e
  have a := (s.pull.ana x v).differentiableAt.hasDerivAt
  have b := ((Rigidity.marks s.pull (show i+1 ≤ n from l)).ana x v).differentiableAt.hasDerivAt
  have t := (((a.fun_sub b).fun_mul
    ((m.ana x v).differentiableAt.hasDerivAt.cexp.sub_const 1)).congr_of_eventuallyEq
    (show (fun t ↦ t-g t) =ᶠ[𝓝 x] _ from (isOpen_ball.eventually_mem v).mono
      (fun _ w ↦ (m.trace _ w).symm))).unique ((hasDerivAt_id' x).fun_sub a)
  rw [e,sub_self,mul_zero,zero_add,one_mul,meet e₀,e₀] at t
  rw [← t,norm_mul,← dist_eq_norm,return_offset]

end Setting

namespace Test
variable (s : Test a R n g f)
include s

public lemma cross (v : x ∈ closedBall a R) (e : g x = x) :
    ‖deriv f x‖ = ‖dyn x n‖^2*‖1-deriv g x‖ := by
  have b : ball x R ⊆ ball a (2*R) := ball_subset_ball' (by linarith [mem_closedBall.mp v])
  have q : Pull x R n g := ⟨s.pull.ana.mono b,fun _ p ↦ s.pull.ends _ (b p)⟩
  have w := q.crossing_at (k:=0) s.pos e (by simpa using s.free x (s.inner v))
  simp only [Nat.zero_add,critical,deriv_id,show dyn x 0 = 1 from rfl,one_mul] at w
  have t := s.jacobian (s.inner v) e
  rw [centerDerivative,w,norm_mul,norm_mul,norm_mul,Complex.norm_two] at t
  linarith only [t]

end Test

end Double

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
