module

public import MandelbrotArea.PhaseVelocity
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
Small movement relative to a preimage branch

Apply the level-set estimate to the logarithm of the quotient of a
critical orbit mark by a moving preimage with the same depth.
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

@[expose] public def width (R A : ℝ) := R/(1024*rate A)

namespace Region
variable (s : Region a R n A)
include s

public lemma positive : 0 < width R A := by
  have y := rate_pos s.size
  exact div_pos s.pos (by positivity)

public lemma width_le : width R A ≤ R :=
  div_le_self s.pos.le (by linarith only [rate_large s.size])

public lemma sub : ball a (width R A) ⊆ closedBall a R :=
  (ball_subset_ball s.width_le).trans ball_subset_closedBall

public lemma nonzero (l : i < n) (u : Pull a (2*R) (n-i) F)
    (v : x ∈ ball a (2*R)) : F x ≠ 0 := by
  intro d
  have m := u.ends x v
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
  rw [d,e,zero_start] at m
  exact s.free x v k (by omega) m

public lemma relative (l : i < n) (u : Pull a (2*R) (n-i) F) (e : F a = critical i a)
    (t : z ∈ ball a (width R A)) : 2 * ‖critical i z / F z - 1‖ < 1 := by
  let V := fun v ↦ critical i v / F v
  have d : AnalyticOnNhd ℂ V (ball a (2*R)) := fun x v ↦
    ((critical_entire i).analyticAt x).div (u.ana x v) (s.nonzero l u v)
  obtain ⟨h,y,_,k⟩ := d.exists_log (fun x v ↦ div_ne_zero (s.free x v i l) (s.nonzero l u v))
  have q : exp (h a) = 1 := by
    have w : a ∈ ball a (2*R) := s.inner (mem_closedBall_self s.pos.le)
    rw [← k _ w,show V a = critical i a / F a from rfl,e,div_self (s.free _ w i l)]
  rw [show critical i z / F z = exp (h z) from k _ (s.inner (s.sub t))]
  refine LevelLog.interior (y.mono s.inner) s.pos q (rate_large s.size) ?_ t
  intro x v b
  have p := s.inner v
  have w := s.nonzero l u p
  have j : ∀ t ∈ ball a (2*R), F t * exp (h t) = critical i t := fun t ht ↦ by
    rw [← k t ht]; exact mul_div_cancel₀ _ (s.nonzero l u ht)
  have eq := j x p
  rw [b,mul_one] at eq
  have m := (((u.ana _ p).differentiableAt.hasDerivAt.fun_mul
    (y _ p).differentiableAt.hasDerivAt.cexp).congr_of_eventuallyEq
    (show critical i =ᶠ[𝓝 x] _ from (isOpen_ball.eventually_mem p).mono
      (fun _ hx ↦ (j _ hx).symm))).deriv
  rw [b,mul_one,one_mul] at m
  have g := s.crossing v l u eq
  rw [m,add_sub_cancel_left,norm_mul,← eq] at g
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr w)
  linarith only [g]

end Region

end Crowd

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
