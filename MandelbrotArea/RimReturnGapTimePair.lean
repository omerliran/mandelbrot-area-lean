module

public import MandelbrotArea.RimReturnGapMomentWindow
public import MandelbrotArea.LocalCubicReturn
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
# A contact whose time is at most the gap between two given returns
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

public theorem pair (t : 0 < R) (l : i < j)
    (h : 4 * ‖critical i c‖^2 * ‖dyn c j‖ < R*‖dyn c (i+1)‖) :
    ∃ m : ℕ, m+1 ≤ j-i ∧ ∃ g v, Hit c j m R g v := by
  let m := j-(i+1)
  have u : i+1 = j-m := by unfold m;omega
  by_cases K : Backward.Inverse c (critical j c) (critical (j-m) c) m R
  · obtain ⟨g,F,G⟩ := K
    have S := F.slope origin
    rw [G,← u,mulAt] at S
    have D := dyn_add c (i+1) m
    rw [show m+(i+1) = j by omega,(state c _ m).2.deriv] at D
    have X : ‖dyn c j‖ * ‖deriv g 0‖ = R*‖dyn c (i+1)‖ := by
      rw [D,norm_mul,mul_right_comm,S]
    have V : c ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [mem_ball,G,← u,dist_comm,square_distance]
      apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c j))
      linarith only [h,X]
    obtain ⟨v,e,E⟩ := koebe_quarter F.ana F.inj V
    exact ⟨m,by omega,g,v,⟨by omega,F,G,e,E⟩⟩
  obtain ⟨k,q,H⟩ := ContactsAtScale.first t (by omega : m ≤ j) K
  exact ⟨k,by omega,H⟩

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
