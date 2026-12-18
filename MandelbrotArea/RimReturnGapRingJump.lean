module

public import MandelbrotArea.RimReturnGapRingAdvance
public import MandelbrotArea.RescaleJump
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
# Actual critical orbit expansion from an empty annulus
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
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma widen (h : Rescaling.Branch c n q (128*K) d) (t : 32 ≤ K) (l : q < k) :
    Rescaling.Branch c k q K d := by
  obtain ⟨y,e,u⟩ := h.zero
  have p : K ≤ 128*K := by linarith only [t]
  exact ⟨h.positive,t,l,h.univalent.mono
    (ball_subset_ball (mul_le_mul_of_nonneg_right p h.positive.le)),
    y,e,(mul_le_mul_of_nonneg_right p dist_nonneg).trans_lt u⟩

public theorem GapAt.jump (v : GapAt c (k-i-1) (128*K) (sqsize c c i))
    (h : Rescaling.Branch c (k-i-1) q (128*K) (sqsize c c i)) (s : NoShort c k)
    (g : i+1+q = j) (t : 32 ≤ K) :
    Jump c c k K i j ∧ K*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ ∧ Radial c k j K := by
  have b : q < k-i-1 := h.short
  have s' := s.weaken (show k-i-1 ≤ k by omega)
  have u : Rescaling.gap i j = q := by unfold Rescaling.gap;omega
  have p := h.positive
  have L : sqsize c c i * ‖dyn c q‖ ≤ 8 * ‖critical j c‖ := h.across rfl g
  have Q := mul_lt_mul_of_pos_left (h.gain s') p
  have W := pow_le_pow_left₀ (mul_nonneg p.le (norm_nonneg _)) L 2
  have X : K*sqsize c c i < 144*sqsize c c j := by
    rw [show sqsize c c j = ‖critical j c‖^2 by rw [sqsize,critical_eq]]
    linarith only [Q,W,sq_nonneg ‖critical j c‖]
  refine ⟨⟨by omega,by omega,?_,X,?_,?_⟩,?_,v.advance h s' g (by linarith only [t])⟩
  · rw [u]
    exact widen h t (by omega)
  · rw [u,← critical_eq]
    linarith only [h.offset,L,norm_nonneg (critical j c)]
  · intro m a z r y e
    exact ((v.weaken p (show K ≤ 128*K by linarith only [t])) _ (by omega) _ e).elim
      r.not_gt y.not_gt
  linarith only [h.derivative s' rfl g]

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
