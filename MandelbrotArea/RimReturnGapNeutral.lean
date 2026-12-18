module

public import MandelbrotArea.RimReturnGapBeyond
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
# The derivative cannot drop at returns on the nearest-distance scale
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

public lemma slope_compare (s : NoShort c n)
    (h : Backward.Inverse c (critical n c) c n R)
    (l : i < n) (p : 0 < β) (q : β ≤ 1)
    (w : dist (critical i c) (critical n c) ≤ β^2*R) :
    ‖dyn c i‖ ≤ (1+β)^3 * ‖dyn c n‖ := by
  obtain ⟨g,H,y⟩ := h
  have G := Backward.through H (Nat.sub_le n i)
  rw [show n-(n-i)=i by omega] at G
  have X := radius_le (s _ (Nat.sub_le _ _)) G p q
  have E := G.slope origin
  rw [comp_apply,y,← critical_eq] at X E
  have J : β*R*‖dyn c i‖ ≤
      (1+β)^2 * (dist (critical i c) (critical n c) + β*R) * ‖dyn c n‖ := by
    rw [Visits.chain_rule l.le,norm_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right X (norm_nonneg _))
    rw [mul_assoc,mul_comm ‖deriv ((quad c)^[i] ∘ g) 0‖,E]
  apply le_of_mul_le_mul_left _ (mul_pos p H.pos)
  linarith only [J,mul_le_mul_of_nonneg_right w
    (mul_nonneg (sq_nonneg (1+β)) (norm_nonneg (dyn c n)))]

public lemma small_increase (p : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ (1+β)^3 ≤ 1+ε := by
  let β := min 1 (ε/7)
  have B : 0 < β := lt_min one_pos (by positivity)
  have U : β ≤ 1 := min_le_left _ _
  have T : β ≤ ε/7 := min_le_right _ _
  refine ⟨β,B,U,?_⟩
  linarith only [T,mul_le_mul_of_nonneg_right U B.le,
    mul_le_mul_of_nonneg_right U (sq_nonneg β)]

public theorem neutral (s : InfiniteReturns c) (h : Missing c) (a : 0 < A) (k : 0 < K)
    (p : 0 < ε) :
    ∀ᶠ n in atTop, Low c A n → ∀ i, Visits.Near c n n i → ∀ j < n,
      dist (critical j c) (critical n c) ≤ K * dist (critical i c) (critical n c) →
      ‖dyn c j‖ ≤ (1+ε)*‖dyn c n‖ := by
  obtain ⟨β,t,q,v⟩ := small_increase p
  filter_upwards [beyond_near s h a (show 0 < K/β^2 by positivity)] with n H
  intro b i y j l w
  refine (slope_compare (no_short s n) (H b i y) l t q ?_).trans
    (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  rwa [← mul_assoc,mul_div_cancel₀ _ (by positivity : β^2 ≠ 0)]

public theorem low_nearest (s : InfiniteReturns c) (h : Missing c) (a : 0 < A)
    (p : 0 < ε) :
    ∀ᶠ n in atTop, Low c A n → ∀ i, Visits.Near c n n i →
      ‖dyn c i‖ ≤ (1+ε)*‖dyn c n‖ := by
  filter_upwards [neutral s h a one_pos p] with n u
  intro b i y
  exact u b i y i y.1 (by rw [one_mul])

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
