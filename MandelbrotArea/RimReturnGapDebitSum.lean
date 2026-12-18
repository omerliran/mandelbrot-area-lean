module

public import MandelbrotArea.RimReturnGapDebitChart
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
# A relative derivative sum in the terminal interval of one earlier period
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

public theorem one_sum (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting → Shielded c n B →
      j < n → ‖critical j c‖ ≤ C*‖critical n c‖ →
        ∃ I : Finset ℕ, Active c n ((1+T)*‖critical n c‖) I ∧
          (∀ i ∈ I, n-i ≤ j+1) ∧
          ‖dyn c n‖ < T * ∑ i ∈ I, ‖critical n c‖*FoldScale.rate c i := by
  obtain ⟨D,v,H⟩ := chart b a
  let T := 34*D
  have t : 1 ≤ T := by unfold T; linarith only [v]
  have t₀ := one_pos.trans_le t
  refine ⟨T,t,?_⟩
  intro c n j s h l z
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have E : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  obtain ⟨g,U,I,J,X,L⟩ := short_prefix s P (mul_pos t₀ P) (by omega : j+1 ≤ n)
  refine ⟨I,by rwa [add_mul,one_mul],fun i e ↦ by have := X i e;omega,?_⟩
  by_contra! q
  have W := mul_le_mul_of_nonneg_left L t₀.le
  have Z : T*(‖critical n c‖*(‖dyn c n‖/(T*‖critical n c‖))) = ‖dyn c n‖ := by
    rw [← mul_assoc,mul_div_cancel₀ _ (mul_pos t₀ P).ne']
  rw [mul_add,Z] at W
  have k := mul_le_mul_of_nonneg_right (H s h (by omega : j < n-(n-(j+1))) z U)
    (weight_nonneg c (n-(j+1)) g)
  rw [U.final_slope] at k
  unfold T at W q
  linarith only [W,q,k,E]

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
