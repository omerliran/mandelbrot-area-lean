module

public import MandelbrotArea.LandingCases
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
# Size and derivative bounds along an initial part of the orbit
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

public structure Control (c : ℂ) (j : ℕ) (u : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1/16
  count : (j:ℝ)*u ≤ 1
  low : ∀ i ≤ j, u ≤ ‖dyn c i‖
  high : ∀ i ≤ j, u*‖dyn c i‖ ≤ 1

namespace Control
variable (h : Control c j u)
include h

public lemma one : u ≤ 1 := by linarith [h.small]

public lemma down (a : l ≤ k) : u^k ≤ u^l :=
  pow_le_pow_of_le_one h.pos.le h.one a

public lemma lower (a : i < j) : u^2 ≤ 2 * ‖critical i c‖ := by
  have l := mul_le_mul_of_nonneg_left (h.low (i+1) a) h.pos.le
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at l
  linarith only [l,mul_le_mul_of_nonneg_left (h.high i a.le)
    (norm_nonneg (critical i c))]

public lemma prior (a : i ≤ j) (k : ℕ) :
    (i:ℝ) * u^(k+2) ≤ u * u^k := by
  have l : (i:ℝ)*u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast a) h.pos.le).trans h.count
  rw [show k+2 = 1+(1+k) by omega,pow_add,pow_add,pow_one,← mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg h.pos.le (pow_nonneg h.pos.le k)) l

public lemma after (a : i ≤ j) (k : ℕ) :
    u^(k+1) * ‖dyn c i‖ ≤ u^k := by
  rw [pow_succ,mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg h.pos.le _) (h.high i a)

public lemma allowance (a : i ≤ j) (k : ℕ) :
    (i:ℝ)*u^(k+2) ≤ u^k/16 := by
  have := h.pos
  linarith only [h.prior a k,mul_le_mul_of_nonneg_right h.small (pow_nonneg this.le k)]

public lemma loss (a : 8 ≤ k) : 5 * u^(2*k) ≤ u^(k+5) := by
  have b : u^(2*k) ≤ u^((k+5)+1) := h.down (by omega)
  rw [pow_succ] at b
  linarith only [b,mul_le_mul_of_nonneg_left h.small (pow_nonneg h.pos.le (k+5)),
    pow_pos h.pos (k+5)]

end Control

end Span

end
end MandelbrotArea.Periods.Ramified
