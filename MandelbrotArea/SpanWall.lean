module

public import MandelbrotArea.SpanLinear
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
# A lower bound at the edge of the initial disk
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

namespace Control
variable (h : Control c j u)
include h

public lemma near (a : i ≤ j) (l : 8 ≤ k) (v : ‖w-c‖ ≤ u^k)
    (q : ‖t-c‖ ≤ u^(2*k)) : ‖err c t w i‖ ≤ 2*u^k*‖dyn c i‖ :=
  h.gross a v (h.linear a l v q)

public lemma tiny (l : 8 ≤ k) (v : ‖w-c‖ ≤ u^(k+2))
    (q : ‖t-c‖ ≤ u^(2*(k+2))) : ‖err c t w j‖ ≤ u^k := by
  have r := h.near le_rfl (by omega : 8 ≤ k+2) v q
  have p := h.after le_rfl (k+1)
  rw [show k+1+1=k+2 from rfl,pow_succ u k] at p
  linarith only [r,p,mul_le_mul_of_nonneg_left h.small (pow_nonneg h.pos.le k),
    pow_pos h.pos k]

public lemma wall (v : ‖w-c‖ = u^8) (q : ‖t-c‖ ≤ u^16) :
    u^10 < ‖err c t w j‖ := by
  have e := h.linear le_rfl (k:=8) le_rfl v.le q
  have a := norm_sub_norm_le (dyn c j*(w-c)) (err c t w j)
  rw [norm_sub_rev,norm_mul,v] at a
  have y := mul_le_mul_of_nonneg_right (h.allowance le_rfl 8) (norm_nonneg (dyn c j))
  norm_num at y e
  linarith only [e,a,y,mul_le_mul_of_nonneg_right (h.low j le_rfl) (pow_nonneg h.pos.le 8),
    mul_le_mul_of_nonneg_right h.small (pow_nonneg h.pos.le 9),pow_pos h.pos 9]

public lemma away (a : i < j) (v : ‖w-c‖ ≤ u^8) (q : ‖t-c‖ ≤ u^16) :
    u^2/4 ≤ ‖(quad t)^[i] w‖ := by
  have e := h.near a.le (k:=8) le_rfl v q
  have b : u^8 * ‖dyn c i‖ ≤ u^3 := (h.after a.le 7).trans (h.down (by decide))
  have l := norm_sub_norm_le (critical i c) ((quad t)^[i] w)
  rw [norm_sub_rev] at l
  unfold err at e
  linarith only [h.lower a,b,l,e,
    mul_le_mul_of_nonneg_right h.small (pow_nonneg h.pos.le 2),pow_pos h.pos 2]

end Control

end Span

end
end MandelbrotArea.Periods.Ramified
