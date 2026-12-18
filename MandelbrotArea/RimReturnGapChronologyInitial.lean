module

public import MandelbrotArea.RimReturnGapChronologySecond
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
# A bounded starting radius for the remaining order of punctures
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

public theorem initial_bound (b : 1 ≤ B) (k : 1 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {n j m : ℕ} {R : ℝ}, c ∉ attracting → Shielded c n B →
      2*(j+1) ≤ m → m ≤ n → ‖critical j c‖ ≤ C*‖critical n c‖ →
      1 ≤ C*(‖critical n c‖*‖dyn c j‖) → 0 < R →
      ∃ F, Projection c (punctures c R (unit c n B) m) F ∧
        ‖deriv F 0‖ ≤ A * unit c n B := by
  have D := one_pos.trans_le b
  have E := one_pos.trans_le k
  have v := price_pos (mul_pos E D)
  have X := one_pos.trans_le scale_one
  refine ⟨1+B*C^2*price (C*B)*scaleCost,le_add_of_nonneg_right (by positivity),?_⟩
  intro c n j m R s h l u e w p
  have o := unit_pos s b n
  have M := puncture_ball h b p (m:=m) (by omega)
  obtain ⟨F,t,H⟩ := finite_avoidance (by norm_num : 0 < (1:ℝ)/2) (by norm_num) o M
    (by positivity : 0 < 2+R+unit c n B+2*‖c‖) (fun _ r ↦ mem_ball.mpr r.1)
  refine ⟨F,t,?_⟩
  have y := target_estimate s h b k (by omega) l e t.ana t.at_zero H
  have Y : ‖deriv F 0‖ ≤ B*C^2*price (C*B)*scaleCost*unit c n B := by
    rw [unit,← mul_div_assoc,le_div_iff₀ D]
    linarith only [
      mul_le_mul_of_nonneg_right w (show 0 ≤ B*‖deriv F 0‖ by positivity),
      mul_le_mul_of_nonneg_left y (show 0 ≤ B*C*‖critical n c‖ by positivity)]
  rw [add_mul,one_mul]
  exact Y.trans (le_add_of_nonneg_left o.le)

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
