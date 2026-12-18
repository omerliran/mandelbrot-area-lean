module

public import MandelbrotArea.RimReturnGapTimePair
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
# Uniform derivative comparison at two visits to one disk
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma slope (s : c ∉ attracting) (a : 1 ≤ A) (t : 1 ≤ T) (l : j ≤ n)
    (h : ‖critical j c‖ ≤ T*‖critical n c‖)
    (H : (∀ i < n, ‖critical n c‖^2*FoldScale.rate c i ≤ A) ∧ ‖critical n c‖*‖dyn c n‖ ≤ A) :
    ‖critical n c‖*‖dyn c j‖ ≤ 2*A*T := by
  have e := zero_le_one.trans a
  obtain rfl|w := l.eq_or_lt
  · linarith only [H.2,e,mul_le_mul_of_nonneg_left t e]
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have K := H.1 j w
  have q := norm_pos_iff.mpr (LocalSize.no_zero s j)
  rw [FoldScale.rate,← mul_div_assoc,div_le_iff₀ (by positivity)] at K
  apply le_of_mul_le_mul_left _ p
  linarith only [K,mul_le_mul_of_nonneg_left h e]

public theorem scale (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ {c : ℂ} {n i j : ℕ}, c ∉ attracting →
      Shielded c n B → i < j → j ≤ n →
      ‖critical i c‖ ≤ T*‖critical n c‖ → ‖critical j c‖ ≤ T*‖critical n c‖ →
      ε ≤ ‖dyn c (i+1)‖ → ∃ h : ℕ, h+1 ≤ j-i ∧ ∃ g v, Hit c j h (L*‖critical n c‖) g v := by
  obtain ⟨A,a,H⟩ := FoldScale.uniform b
  let L := (8*A*T^3+1)/ε
  have P : 0 < L := by unfold L; positivity
  have E : L*ε = 8*A*T^3+1 := div_mul_cancel₀ _ p.ne'
  refine ⟨L,P,?_⟩
  intro c n i j s h u l x y d
  have q := norm_pos_iff.mpr (LocalSize.no_zero s n)
  apply pair (mul_pos P q) u
  have U := TimeGap.slope s a t l y (H s h)
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) x 2)
    (norm_nonneg (dyn c j)),mul_le_mul_of_nonneg_left U
      (mul_nonneg (sq_nonneg T) q.le),mul_le_mul_of_nonneg_left d (mul_pos P q).le,
    congrArg (fun z ↦ z*‖critical n c‖) E,q]

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
