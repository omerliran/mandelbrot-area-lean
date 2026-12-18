module

public import MandelbrotArea.OrbitEncounter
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
# A critical encounter forces a complementary return

An inverse image that meets the critical value near its center has
small derivative, by exclusion of a shorter attracting cycle.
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

public lemma pull_size (s : c ∉ test (i+1)) (h : Pullback c 0 i R g) :
    ‖deriv g 0‖ ≤ 4*(dist c (g 0) + R^2) := by
  have p := h.pos
  by_contra! t
  obtain ⟨r,a,b⟩ := exists_between (show R^2 < ‖deriv g 0‖/4-dist c (g 0) by linarith)
  apply s (disk_attracts (z:=c) (sq_pos_of_pos p) a ?_)
  intro z u
  have l : z ∈ ball (g 0) (‖deriv g 0‖/4) := mem_ball.mpr
    ((dist_triangle z c _).trans_lt (by linarith only [b,mem_ball.mp u]))
  obtain ⟨w,y,rfl⟩ := koebe_quarter h.ana h.inj l
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',h.solves _ y,quad,add_sub_cancel_right,
    zero_add,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right p.le
    (mem_ball_zero_iff.mp y).le) _

public lemma near_encounter (s : c ∉ test (i+1)) (h : Pullback c 0 i R g)
    (d : c ∈ g '' disk) (j : 64*‖critical i c‖ ≤ R) :
    7 * dist c (g 0) ≤ R^2 := by
  obtain ⟨v,q,e⟩ := d
  have p := h.pos
  have m := h.solves _ q
  rw [e,← critical_eq,zero_add] at m
  rw [m,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at j
  have b : ‖v‖ ≤ 1/64 := le_of_mul_le_mul_left (by linarith only [j]) p
  have k := short_growth h.ana h.inj b
  rw [e] at k
  linarith only [k,pull_size s h]

public lemma return_offset (c : ℂ) (i : ℕ) :
    dist c (critical (i+1) c) = ‖critical i c‖^2 := by
  rw [dist_comm,dist_eq_norm,critical,add_sub_cancel_right,norm_pow]

public theorem FirstHit.complement (h : FirstHit c n) (s : NoShort c n)
    (l : j < n) (a : 4 * ‖critical j c‖^2 * ‖dyn c n‖ < R) :
    ∃ i < n, ‖critical i c‖ < R ∧
      (64*‖critical i c‖ ≤ R → 7*‖critical (n-i-1) c‖^2 ≤ R^2) := by
  obtain ⟨i,u,g,b,t,d⟩ := h.encounter l a
  refine ⟨i,u,?_,fun j ↦ ?_⟩
  · obtain ⟨v,q,e⟩ := d
    have m := b.solves _ q
    rw [e,← critical_eq,zero_add] at m
    rw [m,norm_mul,Complex.norm_real,Real.norm_of_nonneg b.pos.le]
    exact mul_lt_of_lt_one_right b.pos (mem_ball_zero_iff.mp q)
  obtain ⟨v,q,e⟩ := t
  have m := b.solves _ q
  rw [e,stage,Nat.sub_add_cancel u.le,h.hit,zero_add] at m
  have p := (mul_eq_zero.mp m.symm).resolve_left (Complex.ofReal_ne_zero.mpr b.pos.ne')
  subst v
  have y := near_encounter (s _ u) b d j
  rwa [e,show n-i = (n-i-1)+1 by omega,return_offset] at y

end
end MandelbrotArea.Periods.Renorm.Visits
