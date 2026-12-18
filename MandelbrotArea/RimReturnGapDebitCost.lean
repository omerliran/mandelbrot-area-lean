module

public import MandelbrotArea.RimReturnGapDebitShield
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
# A normalized logarithmic bound from an early orbit visit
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
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def charge (B C r : ℝ) :=
  2112 * (scaleCost * C^2 * B) * (Real.log (3/(r^2/B)) + 12)

public lemma charge_bound (b : 1 ≤ B) (p : 0 < r)
    (l : r^2 / B ≤ d) (y : d ≤ scaleCost*(C*r)^2) (u : d ≤ 1/8) :
    0 < charge B C r ∧
    2112 * d * (Real.log (3/d) + 12) / (r^2/B) ≤ charge B C r := by
  have t₀ := one_pos.trans_le scale_one
  have t := one_pos.trans_le b
  have o : 0 < r^2/B := by positivity
  have z := o.trans_le l
  have e : 1 ≤ 3/d := (one_le_div z).mpr (by linarith only [u])
  have g := Real.log_nonneg e
  have X : Real.log (3/d) ≤ Real.log (3/(r^2/B)) :=
    Real.log_le_log (one_pos.trans_le e)
      (div_le_div_of_nonneg_left (by norm_num) o l)
  have Z : d ≤ scaleCost * C^2 * B * (r^2/B) := by
    rw [mul_assoc _ B]
    rw [mul_div_cancel₀ _ t.ne',mul_assoc]
    rwa [mul_pow] at y
  have w : 2112 * d * (Real.log (3/d) + 12) / (r^2/B) ≤ charge B C r := by
    rw [div_le_iff₀ o,charge,mul_right_comm (2112 * _),mul_assoc 2112 (scaleCost*_ * B)]
    gcongr
  exact ⟨lt_of_lt_of_le (by positivity) w,w⟩

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
