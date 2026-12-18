module

public import MandelbrotArea.AntipodalSimple
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Real dynamical and parameter derivatives in visit indexing

We index from the critical point, so the derivative along the critical
value has one fewer factor than the visit number.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

@[expose] public def d (c : ℝ) (i : ℕ) := (dyn (c:ℂ) (i-1)).re
@[expose] public def u (c : ℝ) (i : ℕ) := deriv (fun t ↦ Q t i) c

public lemma crit_Q (c : ℝ) (i : ℕ) : critical i (c:ℂ) = Q c (i+1) := by
  rw [coe_Q,zero_start]

public lemma coe_dyn (c : ℝ) (i : ℕ) : ((dyn (c:ℂ) i).re:ℂ) = dyn (c:ℂ) i := by
  induction i with
  | zero => simp [dyn,orbit]
  | succ i ih =>
    have a := congrArg Complex.im ih
    rw [Complex.ofReal_im] at a
    rw [dyn_succ,crit_Q]
    apply Complex.ext
    · simp
    · simp [← a]

public lemma coe_d (c : ℝ) (i : ℕ) : (d c i:ℂ) = dyn (c:ℂ) (i-1) := coe_dyn _ _

public lemma d_one (c : ℝ) : d c 1 = 1 := by simp [d,dyn,orbit]

public lemma d_next (c : ℝ) {i : ℕ} (p : 0 < i) :
    d c (i+1) = 2*Q c i*d c i := by
  have h : (d c (i+1):ℂ) = ↑(2*Q c i*d c i) := by
    push_cast
    rw [coe_d,coe_d,Nat.add_sub_cancel]
    have t := dyn_succ (c:ℂ) (i-1)
    rw [crit_Q,Nat.sub_add_cancel p] at t
    exact t
  exact_mod_cast h

public lemma diff (c : ℝ) (i : ℕ) : HasDerivAt (fun t ↦ Q t i) (u c i) c := by
  apply DifferentiableAt.hasDerivAt
  induction i with
  | zero => simp [Q_zero]
  | succ i ih =>
    simp only [Q_next]
    exact (ih.pow 2).add differentiableAt_id

public lemma u_zero (c : ℝ) : u c 0 = 0 := by simp [u,Q_zero]

public lemma u_next (c : ℝ) (i : ℕ) : u c (i+1) = 2*Q c i*u c i + 1 := by
  have a := ((diff c i).fun_pow 2).fun_add (hasDerivAt_id' c)
  rw [u]
  simpa [Q_next] using a.deriv

public lemma coe_u (c : ℝ) (i : ℕ) :
    (u c (i+1):ℂ) = deriv (critical i) (c:ℂ) := by
  induction i with
  | zero => simp [u_next,u_zero,critical]
  | succ i ih => rw [u_next,param_succ,crit_Q]; push_cast; rw [ih]

public lemma continuous_Q (i : ℕ) : Continuous (fun c ↦ Q c i) :=
  continuous_iff_continuousAt.mpr fun c ↦ (diff c i).continuousAt

public lemma continuous_d (i : ℕ) : Continuous (fun c ↦ d c i) := by
  cases i with
  | zero => simp [d,dyn,orbit,continuous_const]
  | succ i =>
    induction i with
    | zero => simp [d_one,continuous_const]
    | succ i ih =>
      simp only [d_next _ (Nat.succ_pos _)]
      exact (continuous_const.mul (continuous_Q _)).mul ih

public lemma continuous_u (i : ℕ) : Continuous (fun c ↦ u c i) := by
  induction i with
  | zero => simp [u_zero,continuous_const]
  | succ i ih =>
    simp only [u_next]
    exact ((continuous_const.mul (continuous_Q _)).mul ih).add continuous_const

end RealBounds

end
end MandelbrotArea.Periods.Renorm
