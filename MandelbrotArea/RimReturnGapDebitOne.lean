module

public import MandelbrotArea.RimReturnGapDebitFast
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
# A return in the final interval of exactly the earlier period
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

public lemma advance (g : Crowd.Bounded c n j (A^2) K) (t : ‖critical i c‖ ≤ A*‖critical n c‖) :
    ‖critical (j+(i+1)) c‖ ≤ K*‖critical n c‖ := by
  rw [critical_eq,iterate_add_apply]
  apply g
  rw [mem_closedBall,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,
    ← critical_eq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) t _

public theorem one (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting → Shielded c n B →
      j < n → ‖critical j c‖ ≤ C*‖critical n c‖ →
      ∃ i < n, n-i ≤ j+1 ∧ ‖critical i c‖ ≤ T*‖critical n c‖ := by
  obtain ⟨A,u,H⟩ := Chronology.before b a
  obtain ⟨L,K,v,k,Y⟩ := slow b a (one_le_pow₀ u : 1 ≤ A^2)
  let T := max (max C A) (max L K)
  have C₀ : C ≤ T := le_max_of_le_left (le_max_left _ _)
  have A₀ : A ≤ T := le_max_of_le_left (le_max_right _ _)
  have L₀ : L ≤ T := le_max_of_le_right (le_max_left _ _)
  have K₀ : K ≤ T := le_max_of_le_right (le_max_right _ _)
  refine ⟨T,a.trans C₀,?_⟩
  intro c n j s h l z
  have q := norm_nonneg (critical n c)
  by_contra! w
  have U : 2*(j+1) ≤ n := by
    by_contra! e
    exact (w j l (by omega)).not_ge (z.trans (mul_le_mul_of_nonneg_right C₀ q))
  obtain ⟨i,p,g,d⟩ := H s h U z
  have X : j+1 < n-i := by
    by_contra! e
    exact (w i p e).not_ge (d.trans (mul_le_mul_of_nonneg_right A₀ q))
  have G := Y s h l z (fun _ u v ↦ (mul_le_mul_of_nonneg_right L₀ q).trans_lt (w _ u v))
  exact (w (j+(i+1)) (by omega) (by omega)).not_ge
    ((advance G d).trans (mul_le_mul_of_nonneg_right K₀ q))

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
