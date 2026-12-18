module

public import MandelbrotArea.RimReturnGapMomentIncrement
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
# Summing reciprocal differences along a suffix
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
namespace ReverseMoment
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma chain (s : c ∉ attracting) (p : 0 < ε) (u : i ≤ q) (l : q ≤ n)
    (b : 16*squares c q n ≤ ε^2) (a : offset c i q x ≠ 0)
    (v : ∀ k, q ≤ k → k < n → ‖offset c i k x‖*ε ≤ 1) :
    offset c i n x ≠ 0 ∧
    ‖(offset c i n x)⁻¹ + tail c q n - (offset c i q x)⁻¹‖ * ε ≤ 2*squares c q n := by
  induction l using Nat.decreasingInduction with
  | self => exact ⟨a, by simp [tail,squares]⟩
  | of_succ j t ih =>
    obtain ⟨e,w⟩ := increment s u (v j le_rfl t) (small_weight p b le_rfl t) a
    have g : 16*squares c (j+1) n ≤ ε^2 := by
      linarith only [b, less c n (Nat.le_succ j)]
    obtain ⟨o,m⟩ := ih (Nat.le_succ_of_le u) g e (fun k h ↦ v k (Nat.le_of_succ_le h))
    refine ⟨o,?_⟩
    rw [tail_step, squares_step, show (offset c i n x)⁻¹ +
          (weightAt c j + tail c (j+1) n) - (offset c i j x)⁻¹ =
        ((offset c i (j+1) x)⁻¹ + weightAt c j - (offset c i j x)⁻¹) +
          ((offset c i n x)⁻¹ + tail c (j+1) n - (offset c i (j+1) x)⁻¹) by ring]
    apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) p.le)
    linarith only [m,w]

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
