module

public import MandelbrotArea.RimReturnGapDebitCollapse
public import MandelbrotArea.RescaleCrowdBound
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
# Uniform estimates at an earlier visit and comparison with the terminal scale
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

public lemma older (s : c ∉ attracting) (b : 1 ≤ B) (h : Shielded c n B)
    (l : j ≤ n) : ‖critical n c‖^2 ≤ B * scaleCost * ‖critical j c‖^2 := by
  obtain ⟨x,⟨m,y,X⟩,w⟩ := first_root s j
  rw [mul_assoc]
  exact (h m (y.trans l) _ X).trans (mul_le_mul_of_nonneg_left w (zero_le_one.trans b))

public lemma older_shield (h : Shielded c n B) (l : j ≤ n)
    (t : ‖critical j c‖ ≤ C*‖critical n c‖) :
    Shielded c j (C^2 * B) := by
  intro i y z Y
  apply (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ (y.trans l) _ Y) (sq_nonneg _)

public lemma older_disk (s : c ∉ attracting) (b : 1 ≤ B) (h : Shielded c n B)
    (l : j ≤ n) (t : ‖critical j c‖ ≤ C*‖critical n c‖)
    (a : 1 ≤ A) (k : 1 ≤ K) (p : Crowd.Bounded c j j (A*(B*scaleCost)) K) :
    Crowd.Bounded c n j A (K*C) := by
  intro z u
  have V := older s b h l
  rw [mul_assoc K]
  apply le_trans _ (mul_le_mul_of_nonneg_left t (zero_le_one.trans k))
  apply p
  rw [mul_assoc]
  exact closedBall_subset_closedBall (mul_le_mul_of_nonneg_left V (zero_le_one.trans a)) u

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
