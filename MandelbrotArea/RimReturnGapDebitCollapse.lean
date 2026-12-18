module

public import MandelbrotArea.RimReturnGapDebitShort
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
# Uniform coalescence near a shielded terminal return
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

public theorem collapse (b : 1 ≤ B) (a : 1 ≤ C) (p : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n m : ℕ}, c ∉ attracting → Shielded c n B → m ≤ n →
      (∀ i < n, n-i ≤ m → T*‖critical n c‖ < ‖critical i c‖) →
      ∀ {i j : ℕ} {x y : ℂ}, i < m → j < m → (quad c)^[i] x = 0 → (quad c)^[j] y = 0 →
      dist x c ≤ C*‖critical n c‖^2 → dist y c ≤ C*‖critical n c‖^2 →
      dist x y < ε*‖critical n c‖^2 := by
  let L := Real.log (1+ε⁻¹)
  have E : 1 ≤ 1+ε⁻¹ := le_add_of_nonneg_right (by positivity)
  have D : 0 ≤ L := Real.log_nonneg E
  have F : Real.exp (-L) ≤ ε := by
    unfold L
    rw [Real.exp_neg,Real.exp_log (one_pos.trans_le E),inv_le_comm₀ (one_pos.trans_le E) p]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨k,k₀⟩ : ∃ k : ℕ, 16384 ≤ k := ⟨_,le_rfl⟩
  let Y := 2112 * (C*B) * (Real.log (2*(C*B)) + L + 12)
  let V := Gap.price * (256*scaleCost*B*Y^k)
  have W := one_le_mul_of_one_le_of_one_le a b
  have g := Gap.price_pos
  have J := one_pos.trans_le scale_one
  have X := one_pos.trans_le b
  have Z := one_pos.trans_le a
  have G := Real.log_nonneg (show 1 ≤ 2*(C*B) by linarith only [W])
  have Y₀ : 0 < Y := by unfold Y;positivity
  have V₀ : 0 < V := by unfold V;positivity
  refine ⟨2+V,by linarith only [V₀],?_⟩
  intro c n m s h e R i j x y u v H K M N
  obtain ⟨sp,A,Q⟩ := shield s b h
  have q := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have r : 0 < (1+V)*‖critical n c‖ := by positivity
  have t (l) (k : n-m ≤ l) (d : l < n) :
      ‖critical n c‖+(1+V)*‖critical n c‖ ≤ ‖critical l c‖ := by
    linarith only [R _ d (by omega)]
  have U : C*‖critical n c‖^2 = C*B*unit c n B := by
    rw [Chronology.unit,mul_assoc C,mul_div_cancel₀ _ X.ne']
  apply lt_of_lt_of_le (sp.merge s r e t k₀ A Q D W ?_
    u v H K (M.trans_eq U) (N.trans_eq U))
  · exact mul_le_mul F (div_le_self (sq_nonneg _) b) sp.positive.le p.le
  change Gap.price * (amplitude c n B * Y^k) < _
  rw [amplitude,mul_right_comm (256*scaleCost*B),← mul_assoc Gap.price]
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_left _ one_pos) q

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
