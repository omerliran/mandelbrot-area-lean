module

public import MandelbrotArea.RunWindow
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
# Data of a block in the original parameter

Only values at the tested parameter are used. The variable i labels
the end of the (i+1)-st group of q iterates. The dynamical product
omits the first iterate from zero.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace BlockData

@[expose] public def H (c : ℂ) (q i : ℕ) : ℝ :=
  ‖dyn c (q*(i+1)-1)‖ / ‖dyn c (q-1)‖

@[expose] public def J (c : ℂ) (q m i : ℕ) : ℝ :=
  ‖deriv (critical (q*(i+1)-1)) c‖ / (‖deriv (critical (q*(m+1)-1)) c‖ * H c q m)

@[expose] public def P (c : ℂ) (q m i : ℕ) : ℝ := H c q i / H c q m ^ 2

@[expose] public def amount (c : ℂ) (q m i : ℕ) : ℝ :=
  P c q m i + J c q m i + J c q m 0

/-- Return sizes and exclusion of an earlier landing at the final scale. -/
public structure Positions (c : ℂ) (q m : ℕ) : Prop where
  pos : 0 < m
  bounded : ∀ i < m, ‖mark c q (i+1)‖ ≤ 5/2
  last : ‖mark c (q*(m+1)) 1‖ ≤ 5/2
  active : ∀ i ≤ m, 0 < H c q i
  apart : ∀ i < m, 10 ≤ ‖mark c q (i+1)‖ * H c q m

/-- One block with two perturbations, determined by the critical
orbit and its derivatives at c. -/
public structure Check (c : ℂ) (q m : ℕ) : Prop extends Positions c q m where
  simple : deriv (critical (q*(m+1)-1)) c ≠ 0
  bound : load (P c q m) (amount c q m) m ≤ 1/100000000

end BlockData

open BlockData

namespace Window

variable (W : Window) (s : ℂ)

public lemma param_slope : HasDerivAt W.param W.t s := by
  unfold param
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul W.t).const_add W.a

public lemma U_original (i : ℕ) :
    W.U s i = deriv (critical (W.q*(i+1)-1)) (W.param s) * W.t / W.r := by
  have a : HasDerivAt (fun z ↦ W.spine z 0 i) (W.U s i) s :=
    (W.spine_entire i _).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s 0)) rfl
  have k := (critical_entire (W.q*(i+1)-1) (W.param s)).hasDerivAt.comp s (W.param_slope s)
  have e : (fun z ↦ W.r * W.spine z 0 i) = critical (W.q*(i+1)-1) ∘ W.param := by
    ext z
    rw [W.spine_orbit,mul_zero,zero_add,comp_apply,critical_eq]
  have t := a.const_mul W.r
  rw [e] at t
  rw [← t.unique k,mul_div_cancel_left₀ _ W.rp]

variable {W s}

namespace Good

variable (g : W.Good) (hs : ‖s‖ ≤ 3)
include g hs

public lemma V0 : 99/100 ≤ ‖W.V s 0‖ ∧ ‖W.V s 0‖ ≤ 101/100 :=
  (g.partial_bounds hs (by norm_num : ‖(0:ℂ)‖ ≤ 12)).2

public lemma U0 : 99/100 ≤ ‖W.U s 0‖ ∧ ‖W.U s 0‖ ≤ 101/100 :=
  (g.partial_bounds hs (by norm_num : ‖(0:ℂ)‖ ≤ 12)).1

public lemma vpos : 0 < ‖W.V s 0‖ := by linarith [(g.V0 hs).1]

public lemma before : dyn (W.param s) (W.q-1) ≠ 0 := by
  have h := norm_pos_iff.mp (g.vpos hs)
  rw [V_original,Nat.zero_add,mul_one] at h
  exact right_ne_zero_of_mul h

public lemma factors (i : ℕ) :
    H (W.param s) W.q i * ‖W.V s 0‖ = ‖W.V s i‖ := by
  have p := norm_pos_iff.mpr (g.before hs)
  rw [H,V_original,Nat.zero_add,mul_one,V_original,norm_mul,norm_mul]
  field_simp

end Good

public lemma position (i : ℕ) :
    ‖mark (W.param s) W.q (i+1)‖ = ‖W.V s 0‖ * ‖W.Z s i‖ := by
  rw [W.mark_eq,norm_mul]
  rfl

end Window

end
end MandelbrotArea.Periods.Renorm
