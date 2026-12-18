module

public import MandelbrotArea.ContactCoverage
public import MandelbrotArea.ContinueInverse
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
# An encounter during the inverse construction at a periodic center

Over a large enough disk about zero the branch following the orbit
backward has to meet the critical value at some earlier step. The
threshold uses the final derivative and one previous return.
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

public lemma FirstHit.pull_stops (h : FirstHit c n) (l : j < n)
    (a : 4 * ‖critical j c‖^2 * ‖dyn c n‖ < R) (u : Pullback c 0 n R g)
    (e : c ∈ g '' disk) : False := by
  obtain ⟨z,b,q⟩ := e
  have y := u.solves z b
  rw [q,← critical_eq,h.hit,zero_add] at y
  have p := (mul_eq_zero.mp y.symm).resolve_left (Complex.ofReal_ne_zero.mpr u.pos.ne')
  subst z
  have k := u.slope Charts.center_mem
  rw [q] at k
  have d : critical (j+1) c ∈ ball (g 0) (‖deriv g 0‖/4) := by
    rw [mem_ball,q,dist_eq_norm,critical,add_sub_cancel_right,norm_pow,
      lt_div_iff₀ (by norm_num)]
    apply lt_of_mul_lt_mul_left _ (norm_nonneg (dyn c n))
    change ‖dyn c n‖ * ‖deriv g 0‖ = R at k
    linarith only [a,k]
  obtain ⟨w,t,s⟩ := koebe_quarter u.ana u.inj d
  have f := u.slope t
  have r : (quad c)^[n-(j+1)] (critical (j+1) c) = 0 := by
    rw [stage,Nat.add_sub_of_le l,h.hit]
  rw [s,mulAt,Rigidity.precritical_zero (show n-(j+1) < n by omega) r,norm_zero,zero_mul] at f
  exact u.pos.ne f

public theorem FirstHit.encounter (h : FirstHit c n) (l : j < n)
    (a : 4 * ‖critical j c‖^2 * ‖dyn c n‖ < R) :
    ∃ i < n, ∃ g, Pullback c 0 i R g ∧ critical (n-i) c ∈ g '' disk ∧ c ∈ g '' disk := by
  have r : 0 < R := lt_of_le_of_lt (by positivity) a
  by_contra! v
  have f (i : ℕ) (u : i ≤ n) : ∃ g, Pullback c 0 i R g ∧ critical (n-i) c ∈ g '' disk := by
    induction i with
    | zero => exact Contraction.start r (by rw [Nat.sub_zero,h.hit]; exact mem_ball_self r)
    | succ i ih =>
      obtain ⟨g,p,t⟩ := ih (by omega)
      have b : quad c (critical (n-(i+1)) c) ∈ g '' disk := by
        change critical (n-(i+1)+1) c ∈ g '' disk
        rwa [show n-(i+1)+1 = n-i by omega]
      exact Contraction.next p (v i u g p t) b
  obtain ⟨g,p,t⟩ := f n le_rfl
  rw [Nat.sub_self] at t
  exact h.pull_stops l a p t

end
end MandelbrotArea.Periods.Renorm.Visits
