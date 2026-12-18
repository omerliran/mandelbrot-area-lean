module

public import MandelbrotArea.SpanChange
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
# A prefix bound from the forward derivatives alone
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

public theorem of_upper (s : InfiniteReturns c) (l : 16 ≤ L)
    (m : ((j:ℝ)+1)^3 ≤ L) (g : ∀ i ≤ j, ‖dyn c i‖ ≤ L) : Control c j (1/L) := by
  have p : 0 < L := by linarith
  have v : (j:ℝ) ≤ L :=
    (le_trans (le_add_of_nonneg_right zero_le_one)
      (le_self_pow₀ (show (1:ℝ) ≤ (j:ℝ)+1 by simp) (by decide : 3 ≠ 0))).trans m
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) l,?_,?_,?_⟩
  · rw [one_div,mul_inv_le_iff₀ p,one_mul]
    exact v
  · intro i h
    rw [div_le_iff₀ p,mul_comm]
    exact (cubic (no_short s _)).trans
      (mul_le_mul_of_nonneg_right ((by gcongr : ((i:ℝ)+1)^3 ≤ ((j:ℝ)+1)^3).trans m)
        (norm_nonneg _))
  intro i h
  rw [one_div,inv_mul_le_iff₀ p,mul_one]
  exact g i h

public theorem universal (s : InfiniteReturns c) (j : ℕ) :
    Control c j (1/(16*8^j)) := by
  have w : 1 ≤ (8:ℝ)^j := one_le_pow₀ (by norm_num)
  have v : (8:ℝ)^j ≤ 16*8^j := by linarith
  apply of_upper s (by linarith)
  · apply le_trans _ v
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,mul_comm, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  intro i h
  have x := dyn_bound s.exceptional_mem.1 0 i
  rw [Nat.add_zero,Landing.first,mul_one] at x
  exact x.trans ((show (4:ℝ)^i ≤ 8^j from
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ 8) i).trans
      (pow_le_pow_right₀ (by norm_num) h)).trans v)

end Span

end
end MandelbrotArea.Periods.Ramified
