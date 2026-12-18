module

public import MandelbrotArea.RimReturnGapChronologyBound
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
# All cuts after the prescribed cutoff have bounded total effect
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

public theorem finish (s : c ∉ attracting) (b : 1 ≤ B) (a : 1 ≤ A) (p : 0 < R)
    (o : 64*τ < ‖critical n c‖*‖dyn c n‖) (h : Shielded c n B)
    (t : Bound c n i B R A τ g F) :
    ∃ f, Strip c n 0 R f ∧ ‖critical n c‖^2*FoldScale.weight c 0 f ≤ τ := by
  induction i generalizing g F with
  | zero => exact ⟨_,t.strip,t.value s b a⟩
  | succ i ih =>
    obtain ⟨f,G,U⟩ := t.step s b a p o h
    exact ih U

public theorem late (s : c ∉ attracting) (b : 1 ≤ B) (a : 1 ≤ A) (p : 0 < R)
    (o : 64*τ < ‖critical n c‖*‖dyn c n‖) (h : Shielded c n B)
    (t : Strip c n i R g)
    (P : Projection c (punctures c R (unit c n B) (n-i)) F)
    (y : ‖deriv F 0‖ ≤ A*unit c n B)
    (x : (‖critical n c‖^2*FoldScale.weight c i g)*Real.exp (expense A*A) ≤ τ) :
    ∃ f, Strip c n 0 R f ∧ ‖critical n c‖^2*FoldScale.weight c 0 f ≤ τ := by
  apply finish s b a p o h (g:=g) (F:=F) ⟨t,P,y,?_⟩
  apply le_trans _ x
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (weight_nonneg _ _ _))
  rw [Real.exp_le_exp,div_le_iff₀ (unit_pos s b n),mul_assoc]
  exact mul_le_mul_of_nonneg_left y (expense_pos a).le

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
