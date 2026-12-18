module

public import MandelbrotArea.ReturnGap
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
# Precritical points in the two inverse disks

The Koebe disk about the critical value excludes all precritical
points of smaller depth. In the inverse disk about a later orbit
mark, an extra iterate returns to this first disk.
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

namespace FirstHit
variable (h : FirstHit c n)
include h

public lemma value_excludes (l : k < n) (e : (quad c)^[k] x = 0)
    (s : dist x c < (1/(4*‖dyn c n‖))^2) : False := by
  obtain ⟨f,u⟩ := h.separated.pull (Nat.zero_le n)
  have d : x ∈ ball (f 0) (‖deriv f 0‖/4) := by
    rw [mem_ball,u.origin h.regular (Nat.zero_le n),u.2,orbitRadius,
      show dyn c 0 = 1 from rfl,norm_one,mul_one]
    change dist x c < _
    convert s using 1
    ring
  obtain ⟨z,b,rfl⟩ := koebe_quarter u.1.ana u.1.inj d
  have v := u.1.slope b
  rw [Nat.sub_zero,mulAt,Rigidity.precritical_zero l e,norm_zero,zero_mul] at v
  exact u.1.pos.ne v

public lemma mark_excludes (l : j < n) (i : n-(j+1) < k) (m : k ≤ n)
    (e : (quad c)^[k] x = 0)
    (u : 1 ≤ 8*‖dyn c (j+1)‖) :
    1 ≤ 128 * ‖dyn c n‖^2 * dist x (critical (j+1) c) := by
  by_contra! y
  have b := norm_pos_iff.mpr h.regular
  obtain ⟨f,a⟩ := h.separated.pull l
  have d : x ∈ ball (f 0) (‖deriv f 0‖/4) := by
    rw [mem_ball,a.origin h.regular l,a.2,orbitRadius]
    field_simp
    linarith only [u,y]
  obtain ⟨z,v,rfl⟩ := koebe_quarter a.1.ana a.1.inj d
  let q := n-(j+1)
  have t : ‖(quad c)^[q] (f z)‖ < 1/(4*‖dyn c n‖) := by
    rw [a.1.solves _ v,h.hit,zero_add,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg a.1.pos.le]
    exact mul_lt_of_lt_one_right a.1.pos (mem_ball_zero_iff.mp v)
  apply h.value_excludes (x:=(quad c)^[q+1] (f z)) (k:=k-(q+1)) (by omega)
  · rw [← iterate_add_apply,Nat.sub_add_cancel i,e]
  rw [dist_eq_norm,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  exact pow_lt_pow_left₀ t (norm_nonneg _) (by decide)

end FirstHit

end
end MandelbrotArea.Periods.Renorm.Visits
