module

public import MandelbrotArea.ReturnGrowth
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One-point coverage criterion

The two radii are fixed by the final values of the three recurrences.
No inverse chart, nearby center, or component area occurs in the test.
A preliminary Newton iterate can be used without any convergence
assumption on Newton's method.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Return
noncomputable section

@[expose] public def radius (a : ℂ) (n : ℕ) : ℝ :=
  2*‖critical n a‖ / ‖deriv (critical n) a‖

@[expose] public def width (a : ℂ) (n : ℕ) : ℝ :=
  ‖critical n a‖ / ‖dyn a n‖

@[expose] public def Pass (a : ℂ) (n : ℕ) : Prop :=
  Small a (radius a n) (width a n) n

@[expose] public def size (c a : ℂ) (n : ℕ) : ℝ :=
  ‖dyn a n‖ * (‖critical n a‖ + dist c a*‖deriv (critical n) a‖/2)

@[expose] public def newton (n : ℕ) (c : ℂ) := c - critical n c / deriv (critical n) c

namespace Pass
variable {a : ℂ} {n : ℕ} (h : Pass a n)
include h

public lemma small : Small a (radius a n) (width a n) n := h

public lemma last : scale a (width a n) n = ‖critical n a‖ := by
  rw [scale,width,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h.small.nz)]

public lemma regular : deriv (critical n) a ≠ 0 := by
  intro e
  have k := h.small.rp
  simp [radius,e] at k

public lemma double : linear a (radius a n) n = 2*scale a (width a n) n := by
  rw [linear,radius,h.last,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h.regular)]

public theorem test : Test a (radius a n) n :=
  h.small.test (by rw [h.double,h.last,two_mul])

public theorem cost_bound (c : ℂ) : cost c a (radius a n) n ≤ (144*size c a n)^2 := by
  have b := h.small.steep_control h.double
  rw [h.last] at b
  have pp := h.small.pos le_rfl
  rw [h.last] at pp
  have d := norm_pos_iff.mpr h.regular
  have r := h.small.rp
  have f := (norm_nonneg _).trans (steep_bound (show dist a a ≤ radius a n by
    simpa using r.le) n)
  apply pow_le_pow_left₀ (mul_nonneg (add_nonneg dist_nonneg r.le) f)
  have k := mul_le_mul_of_nonneg_left b (show 0 ≤ dist c a by positivity)
  have j := mul_le_mul_of_nonneg_left b r.le
  apply (mul_le_mul_iff_right₀ r).mp
  have g : radius a n*‖deriv (critical n) a‖ = 2*‖critical n a‖ := by
    rw [radius,div_mul_cancel₀ _ d.ne']
  unfold size
  linarith [congrArg (fun z : ℝ ↦ 72*‖dyn a n‖*dist c a*z) g]

public theorem locate (c : ℂ) : ∃ U : ↑components, period U = n+1 ∧
    dist a (central U).val ≤ radius a n ∧ score c U ≤ (144*size c a n)^2 := by
  obtain ⟨U,p,l,k⟩ := h.test.find c
  exact ⟨U,p,l,k.trans (h.cost_bound c)⟩

public theorem at_parameter : ∃ U : ↑components, period U = n+1 ∧
    score a U ≤ (72*‖dyn a (n+1)‖)^2 := by
  obtain ⟨U,p,_,k⟩ := h.locate a
  refine ⟨U,p,k.trans_eq ?_⟩
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,size,dist_self]
  ring

end Pass

public theorem from_probes {c : ℂ} {K : ℝ} (k : 0 < K)
    (h : ∃ᶠ n : ℕ in atTop, ∃ a : ℂ, Pass a n ∧ size c a n ≤ K) : Ample c := by
  obtain ⟨b,m,g⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose a z r using g
  apply covered m (fun i ↦ (z i).test) (show 0 < (144*K)^2 by positivity)
  intro j
  apply ((z j).cost_bound c).trans
  have w : 0 ≤ size c (a j) (b j) := by unfold size; positivity
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (r j)
    (by norm_num : (0:ℝ) ≤ 144)) 2).trans (le_mul_of_one_le_right (by positivity) (by simp))

public theorem from_returns {c : ℂ} {K : ℝ} (k : 0 < K)
    (h : ∃ᶠ n : ℕ in atTop, Pass c n ∧ ‖dyn c (n+1)‖ ≤ K) : Ample c := by
  apply from_probes (c := c) k
  refine h.mono fun n w ↦ ⟨c,w.1,?_⟩
  have j := w.2
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at j
  rw [size,dist_self]
  linarith

public theorem from_newton {c : ℂ} {K : ℝ} (k : 0 < K)
    (h : ∃ᶠ n : ℕ in atTop, Pass (newton n c) n ∧ size c (newton n c) n ≤ K) :
    Ample c :=
  from_probes k (h.mono fun n w ↦ ⟨newton n c,w⟩)

end
end MandelbrotArea.Periods.Return
