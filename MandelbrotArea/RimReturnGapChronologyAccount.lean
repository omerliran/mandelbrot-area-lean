module

public import MandelbrotArea.RimReturnGapChronologyDebit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# A telescoping upper bound for all subsequent univalent cuts
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def expense (A : ℝ) := 4096*scaleCost*A

public lemma expense_pos (a : 1 ≤ A) : 0 < expense A := by
  have l := one_pos.trans_le a
  have y := one_pos.trans_le scale_one
  unfold expense
  positivity

public lemma pays (a : 1 ≤ A) (r : 0 < ρ)
    (b : Bypass v φ) (m : 1 ≤ 4*scaleCost*A*‖v‖)
    (w : ρ*(1-‖v‖)^2 ≤ 128*(C-D)) :
    1 ≤ ‖deriv φ 0‖ * Real.exp (expense A*(C-D)/ρ) := by
  have l := one_pos.trans_le a
  have y := one_pos.trans_le scale_one
  have U : 1 ≤ 8*scaleCost*A*‖deriv φ 0‖ := by
    linarith only [m,mul_le_mul_of_nonneg_left b.low
      (show 0 ≤ 4*scaleCost*A by positivity)]
  have V : ρ ≤ ‖deriv φ 0‖ * (expense A*(C-D)+ρ) := by
    unfold expense
    linarith only [
      mul_le_mul_of_nonneg_left b.loss r.le,
      mul_le_mul_of_nonneg_left U (show 0 ≤ ρ*(1-‖v‖)^2 by positivity),
      mul_le_mul_of_nonneg_left w (show 0 ≤ scaleCost*A*‖deriv φ 0‖ by positivity)]
  have j := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (expense A*(C-D)/ρ))
    (norm_nonneg (deriv φ 0))
  apply le_trans _ j
  rw [div_add_one r.ne',← mul_div_assoc,one_le_div r]
  exact V

public lemma telescopes (a : 1 ≤ A) (r : 0 < ρ)
    (b : Bypass v φ) (m : 1 ≤ 4*scaleCost*A*‖v‖)
    (w : ρ*(1-‖v‖)^2 ≤ 128*(C-D))
    (s : 0 ≤ K) (e : K*‖deriv φ 0‖ = L) :
    K * Real.exp (expense A*D/ρ) ≤ L * Real.exp (expense A*C/ρ) := by
  rw [show expense A*C/ρ = expense A*(C-D)/ρ + expense A*D/ρ by ring,
    Real.exp_add,← mul_assoc,← e,mul_assoc K]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right s (pays a r b m w))
    (Real.exp_pos _).le

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
