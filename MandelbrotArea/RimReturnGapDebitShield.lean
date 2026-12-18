module

public import MandelbrotArea.RimReturnGapDebitOrigin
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
# Parameter-free costs at a shielded critical return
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

@[expose] public def amplitude (c : ℂ) (n : ℕ) (B : ℝ) := 256*scaleCost*B*‖critical n c‖

public lemma shield (s : c ∉ attracting) (b : 1 ≤ B) (h : Shielded c n B) :
    Spacing c n (unit c n B) ∧
    256*scaleCost*‖critical n c‖ ≤ amplitude c n B ∧
    unit c n B * ‖dyn c n‖ ≤ amplitude c n B := by
  have k := one_pos.trans_le b
  have X := one_pos.trans_le scale_one
  refine ⟨⟨unit_pos s b n,?_⟩,?_,?_⟩
  · intro i l x p
    rw [Chronology.unit,div_le_iff₀' k]
    exact h i l.le x p
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) b) (norm_nonneg _)
  have H := shielded_slope s b h
  rw [Rescaling.critical_step] at H
  rw [Chronology.unit,div_mul_eq_mul_div,div_le_iff₀ k,amplitude]
  linarith only [mul_le_mul_of_nonneg_right H (norm_nonneg (critical n c)),
    show 0 ≤ scaleCost*B^2*‖critical n c‖ by positivity]

public lemma amplitude_pos (s : c ∉ attracting) (b : 1 ≤ B) (n : ℕ) :
    0 < amplitude c n B := by
  have k := one_pos.trans_le b
  have X := one_pos.trans_le scale_one
  have Y := norm_pos_iff.mpr (LocalSize.no_zero s n)
  unfold amplitude
  positivity

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
