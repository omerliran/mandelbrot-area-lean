module

public import MandelbrotArea.SpanControl
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A uniform remainder for a perturbation of the parameter and the starting point
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y v w t : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

namespace Span
variable {i₀ j₀ m l k : ℕ} {u η δ θ τ ρ σ : ℝ}

@[expose] public def err (c t w : ℂ) (i : ℕ) :=
  (quad t)^[i] w - critical i c

public lemma err_step (c t w : ℂ) (i : ℕ) :
    err c t w (i+1) - dyn c (i+1)*(w-c) =
    2 * critical i c * (err c t w i - dyn c i*(w-c)) + (err c t w i)^2 + (t-c) := by
  rw [err,iterate_succ_apply',dyn_succ,show critical (i+1) c = quad c (critical i c) from rfl]
  unfold err quad
  ring

namespace Control
variable (h : Control c j u)
include h

public lemma gross (a : i ≤ j) (v : ‖w-c‖ ≤ u^k)
    (e : ‖err c t w i - dyn c i*(w-c)‖ ≤ (i:ℝ)*u^(k+2)*‖dyn c i‖) :
    ‖err c t w i‖ ≤ 2*u^k*‖dyn c i‖ := by
  have m := norm_sub_norm_le (err c t w i) (dyn c i*(w-c))
  rw [norm_mul] at m
  linarith only [m,e,mul_le_mul_of_nonneg_right (h.allowance a k) (norm_nonneg (dyn c i)),
    mul_le_mul_of_nonneg_left v (norm_nonneg (dyn c i)),
    mul_nonneg (norm_nonneg (dyn c i)) (norm_nonneg (w-c))]

public lemma second (a : i < j) (l : 8 ≤ k)
    (p : ‖err c t w i‖ ≤ 2*u^k*‖dyn c i‖) (q : ‖t-c‖ ≤ u^(2*k)) :
    ‖err c t w i‖^2 + ‖t-c‖ ≤ u^(k+2)*‖dyn c (i+1)‖ := by
  have b := h.pos
  apply le_of_mul_le_mul_left _ (pow_pos b 2)
  have m : u*‖err c t w i‖ ≤ 2*u^k := by
    linarith only [mul_le_mul_of_nonneg_left p b.le,
      mul_le_mul_of_nonneg_left (h.high i a.le) (pow_nonneg b.le k)]
  have v := pow_le_pow_left₀ (by positivity) m 2
  have z : u^2*‖t-c‖ ≤ u^(2*k) :=
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ b.le h.one)).trans q
  have r := h.loss l
  rw [mul_comm 2 k,pow_mul] at r z
  rw [pow_add] at r
  rw [pow_add]
  linarith only [r,v,z,mul_le_mul_of_nonneg_left (h.low (i+1) a) (show 0 ≤ u^k*u^4 by positivity)]

public theorem linear (a : i ≤ j) (l : 8 ≤ k) (v : ‖w-c‖ ≤ u^k) (q : ‖t-c‖ ≤ u^(2*k)) :
    ‖err c t w i - dyn c i*(w-c)‖ ≤ (i:ℝ)*u^(k+2)*‖dyn c i‖ := by
  induction i with
  | zero => simp [err,critical,dyn,orbit]
  | succ i ih =>
    have e := ih (by omega)
    have m := h.second a l (h.gross (by omega) v e) q
    rw [err_step]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_mul,norm_mul,Complex.norm_two,norm_pow,Nat.cast_succ]
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at m ⊢
    linarith only [m,mul_le_mul_of_nonneg_left e (norm_nonneg (critical i c))]

end Control

end Span

end
end MandelbrotArea.Periods.Ramified
