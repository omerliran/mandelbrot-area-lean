module

public import MandelbrotArea.RimReturnGapCounts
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
# Arbitrarily late guided returns with a uniformly bounded count in any prescribed disk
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

@[expose] public def visitsBound (η T : ℝ) : ℝ :=
  (32*(9*stretch (1-η)*T)*((131072*T*((8192*stretch (1-η)^2)/η^4))/η^4))^2

/-- The radius factor is chosen first. The constants in the guided
return, and the count, are allowed to depend on this factor. -/
public theorem controlled (v : 0 < T) :
    ∃ η κ M : ℝ, 0 < η ∧ 0 < κ ∧ ∀ c : ℂ, InfiniteReturns c →
    ∀ δ : ℝ, 0 < δ → ∃ᶠ k in atTop, ‖critical k c‖ < δ ∧
      ∃ n L τ, (τ = η ∨ τ = κ) ∧ Guided c n k L τ ∧
        (∀ i < k, ‖critical i c‖ ≤ T*L → 1 < 16*‖dyn c (i+1)‖) ∧
        ∀ I : Finset ℕ, (∀ i ∈ I, i < k ∧ ‖critical i c‖ ≤ T*L) →
          (I.card : ℝ) ≤ M := by
  obtain ⟨_,η,_,p,r,H⟩ := guided_samples
  obtain ⟨κ,t,u,b⟩ := subscale v
  let B := max (stretch (1-η)) (stretch (1-κ))
  have W : 0 < B := (one_pos.trans_le (stretch_one p r)).trans_le (le_max_left _ _)
  refine ⟨η,κ,max (visitsBound η T) (visitsBound κ T),p,t,?_⟩
  intro c s δ d
  rw [frequently_atTop]
  intro j
  obtain ⟨i,_,e⟩ := (Finset.range (j+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have g := norm_pos_iff.mpr (s.no_center i)
  obtain ⟨k,z,n,L,_,h⟩ := (H c s _ (div_pos (lt_min d g) W)).exists
  obtain ⟨n₀,_,m,_,K,P,τ,A,G,U⟩ := h.early (no_short s n) t u b
  have J : stretch (1-τ) ≤ B := by
    rcases A with rfl|rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  have D := (lt_div_iff₀ W).mp z
  rw [mul_comm] at D
  have V := G.size.trans (mul_le_mul J (P.trans (h.earlier k le_rfl)) G.pos.le W.le)
  obtain ⟨E,F⟩ := lt_min_iff.mp (V.trans_lt D)
  have Q (i) (l : i < m) (x : ‖critical i c‖ ≤ T*K) :
      1 < 16*‖dyn c (i+1)‖ :=
    U _ l (x.trans (mul_le_mul_of_nonneg_left P v.le))
  refine ⟨m,le_of_not_gt (fun l ↦ F.not_ge (e m (Finset.mem_range.mpr (by omega)))),
    E,n₀,K,τ,A,G,Q,?_⟩
  intro I l
  have Y : (I.card:ℝ) ≤ visitsBound τ T :=
    G.count s v (fun i x ↦ (l i x).1) (fun i x ↦ (l i x).2)
      (fun i x ↦ Q _ (l i x).1 (l i x).2)
  rcases A with rfl|rfl
  · exact Y.trans (le_max_left _ _)
  exact Y.trans (le_max_right _ _)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
