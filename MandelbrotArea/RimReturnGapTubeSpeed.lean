module

public import MandelbrotArea.RimReturnGapTubeFloor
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
# Uniform bounds for every earlier logarithmic derivative on a connected tube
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
namespace PhaseTube
open Rescaling Rescaling.Span Rescaling.Growth RootRing Preimages
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem derivative (b : 1 ≤ K) (B : ℝ) (t : 1 ≤ T) (q : 0 < η) (r : η ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {k i : ℕ} {d : ℝ}, Scale c k d K B →
      c ∉ attracting → i < k → c ∈ region c k T η d → x ∈ region c k T η d →
      Growth.Crossing (region c k T η d) (η/8*d) c x →
      d*Rescaling.speed c i x ≤ C := by
  let ε := η/8
  have p : 0 < ε := by unfold ε; positivity
  obtain ⟨W,m,V⟩ := ordering
  obtain ⟨N,G⟩ := capacity T p
  obtain ⟨M,u,H⟩ := floor b t q r
  obtain ⟨C₁,a₁,F⟩ := log_bound p ((10^120*(128*(K*scaleCost)*K*B))^2) u G
  obtain ⟨C₂,_,J⟩ := mark p m G
  refine ⟨max C₁ C₂,a₁.trans (le_max_left _ _),?_⟩
  intro c x k i d h s l o U g
  have y := h.pos
  have Z (z) (v : z ∈ region c k T η d) (w) (j : w ∈ ball z (2*(ε*d))) :
      w ∈ region c k (T+1) (η/2) d :=
    enlarge r y v (by unfold ε at j; linarith only [mem_ball.mp j,mul_pos q y])
  by_cases P : Radial c k i W
  · apply le_trans _ (le_max_left _ _)
    apply F y (fun _ e ↦ e.1) o g (iterate_entire c i)
    · intro z v w j
      exact H h s l (enlarge r y v (by unfold ε at j;linarith only [mem_ball.mp j]))
    · intro z v w j
      rw [(state c w i).2.deriv]
      exact unramified fun _ a ↦ free y (half_pos q) (Z _ v _ j) (a.trans l)
    rw [(state c c i).2.deriv]
    exact h.suffix s l (V s P)
  unfold Radial at P
  push Not at P
  obtain ⟨a,w,L,E,D,R⟩ := P
  have w₀ : w ≠ 0 := by
    intro e
    rw [e,norm_zero,mul_zero] at R
    exact (norm_pos_iff.mpr (LocalSize.no_zero s i)).not_ge R
  apply le_trans _ (le_max_right _ _)
  apply J y (fun _ e ↦ e.1) U g (iterate_entire c i) _ w₀
  · rwa [← critical_eq]
  · rwa [← critical_eq]
  intro v V w' j
  have Y := Z _ V _ j
  refine ⟨free y (half_pos q) Y l,?_⟩
  intro e
  apply free y (half_pos q) Y (show a+i < k by omega)
  rw [iterate_add_apply,e,E]

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
