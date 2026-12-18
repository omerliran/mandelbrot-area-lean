module

public import MandelbrotArea.RimReturnGapSignPrice
import Ray.Analytic.Log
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
# Failure of coverage prevents a uniform gap at any sign of the marked inverse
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

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem descent (s : c ∉ attracting) (f : ¬Ample c) (b : 1 ≤ A) (p : 0 < δ) :
    ∀ᶠ k in atTop, ∀ {n i : ℕ} {L R η : ℝ} {Y : ℂ → ℂ} {a : ℂ},
      Guided c n k L η → Mark c (Y c) k L A → clear c R k → Pull c R k Y →
      0 < R → (1+δ)*dist a c ≤ R → i < k →
      critical (i+1) a = (quad a)^[i+1] (Y a) →
      ∃ x ∈ ball c R, critical i x = (quad x)^[i] (Y x) := by
  obtain ⟨M,t,Q⟩ := price b p
  filter_upwards [late_center f t] with k W
  intro n i L R η Y a h m v g o z l E
  have J : dist a c < R := by
    by_contra! H
    linarith only [z,H,mul_pos p (o.trans_le H)]
  rw [critical_eq,iterate_succ_apply',iterate_succ_apply',quad,quad,← critical_eq] at E
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel E) with e|e
  · exact ⟨a,mem_ball.mpr J,e⟩
  by_contra! d
  obtain ⟨G,u⟩ := Q h m d v g s o z l e
  exact (W le_rfl G).not_ge ((mul_le_mul_of_nonneg_right J.le (norm_nonneg _)).trans u)

public theorem covered (s : c ∉ attracting) (b : 1 ≤ A) (p : 0 < δ)
    (u : ∃ᶠ k in atTop, ∃ n i L R η Y a, Guided c n k L η ∧ Mark c (Y c) k L A ∧
      Apart c R i Y ∧ clear c R k ∧ Pull c R k Y ∧ 0 < R ∧ (1+δ)*dist a c ≤ R ∧
      i < k ∧ critical (i+1) a = (quad a)^[i+1] (Y a)) : Ample c := by
  by_contra f
  obtain ⟨_,⟨_,_,_,_,_,_,_,h,m,d,v,g,o,z,l,e⟩,P⟩ := (u.and_eventually (descent s f b p)).exists
  obtain ⟨_,w,E⟩ := P h m v g o z l e
  exact d _ w E

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
