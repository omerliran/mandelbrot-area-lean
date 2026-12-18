module

public import MandelbrotArea.QuadTransferBend
public import MandelbrotArea.QuadTransferResidue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# The regular term in rescaled coordinates at a deep return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open Punctures

@[expose] public def germ (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (z : ℂ) :=
  critical n c ^ 2 * background c n b (critical n c * z)

public lemma germ_analytic (a : Contacts.Deep c n B) (o : critical n c ≠ 0) :
    AnalyticOnNhd ℂ (germ c n b) (ball 0 B) := by
  intro z t
  have e : critical n c*z ∈ ball (0:ℂ) (B*‖critical n c‖) := by
    rw [mem_ball_zero_iff,norm_mul,mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp t) (norm_pos_iff.mpr o)
  exact analyticAt_const.mul ((holomorphic (b:=b) a _ e).comp
    (analyticAt_const.mul analyticAt_id))

namespace Chain
variable (h : Chain c n b)
include h

public theorem local_form (z : ℂ) :
    critical n c ^ 2 * form c n b (critical n c*z) =
      2/z^2 + (1-critical n c*mass b n)/z + germ c n b z := by
  have o := regular_point h.regular le_rfl
  by_cases e : z = 0
  · simp [e,form,germ]
  unfold form germ
  rw [h.last]
  field_simp

public theorem constant_term (p : 0 < B) (a : Contacts.Deep c n (B+1)) :
    B * ‖germ c n b 0 + 2*critical n c^2 * mass b n - 2*model n c‖ ≤ 8*‖model n c‖ := by
  have o := regular_point h.regular le_rfl
  have v := norm_pos_iff.mpr o
  have j : ∀ i < n, B*‖critical n c‖ ≤ ‖critical i c - critical n c‖ := by
    intro i l
    linarith only [a i l,norm_sub_norm_le (critical i c) (critical n c)]
  have e := bend_bound h.regular (by positivity) j
  have k : germ c n b 0 + 2*critical n c^2 * mass b n - 2*model n c =
      2*critical n c^2 * bend c n := by
    rw [germ,mul_zero,h.origin,h.first,model]
    field_simp
    ring
  rw [k,norm_mul,norm_mul,Complex.norm_two,norm_pow,model,norm_mul]
  linarith only [mul_le_mul_of_nonneg_right e v.le]

public theorem normalized (a : Contacts.Deep c n 9) (y : deriv (model n) c = 0) :
    ‖model n c‖ ≤ ‖germ c n b 0‖ ∧ ‖germ c n b 0‖ ≤ 3*‖model n c‖ := by
  have t := h.constant_term (B:=8) (by norm_num) (by norm_num; exact a)
  rw [h.stationary.mp y,mul_zero,add_zero] at t
  have u := norm_sub_norm_le (germ c n b 0) (2*model n c)
  have v := norm_sub_norm_le (2*model n c) (germ c n b 0)
  rw [norm_mul,Complex.norm_two] at u v
  rw [norm_sub_rev] at v
  constructor <;> linarith only [t,u,v]

end Chain

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
