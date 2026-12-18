module

public import MandelbrotArea.RimReturnGapTubeExterior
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
# Absolute suffix ordering with no matching assumption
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

public theorem ordering : ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {k i : ℕ},
    c ∉ attracting → Radial c k i B → Suffix c k i 1 := by
  obtain ⟨C,b,H⟩ := RootRing.rate
  let B := max (max C 1024) (64*scaleCost)
  have Q : max C 1024 ≤ B := le_max_left _ _
  have u := (le_max_left _ _).trans Q
  have t := (le_max_right _ _).trans Q
  have o : 0 < B := by linarith only [t]
  have l : C*B ≤ B^2 := by rw [sq];exact mul_le_mul_of_nonneg_right u o.le
  refine ⟨B,by linarith only [t],?_⟩
  intro c k i s h
  have a : NoShort c k := fun _ _ w ↦ s (mem_iUnion.mpr ⟨_,w⟩)
  suffices ∀ n : ℕ, ∀ i : ℕ, k-i ≤ n → Radial c k i B → Suffix c k i 1 from this _ _ le_rfl h
  intro n
  induction n with
  | zero => intro i r z j l m;omega
  | succ n ih =>
    intro i r z m v j
    rcases H (v.trans j) a (by linarith only [t]) o l z with x|⟨q,M,_,E⟩
    · exact exterior_suffix x s (le_max_right _ _) _ v j
    have x := M.lt
    rw [one_mul]
    rcases lt_or_ge q m with y|y
    · have F := ih q (by omega) E _ y j
      rw [one_mul] at F
      have U := M.increase (by linarith only [t])
      rw [sqsize,sqsize,← critical_eq,← critical_eq] at U
      exact ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp U).trans F
    have W : B*sqsize c c i ≤ 512*sqsize c c m := by
      rcases y.eq_or_lt with rfl|a'
      · linarith only [M.growth,show 0 ≤ sqsize c c m by unfold sqsize; positivity]
      exact RootRing.between M a v a'
    have V : sqsize c c i < sqsize c c m := by
      linarith only [W,M.scale.positive,mul_le_mul_of_nonneg_right t M.scale.positive.le]
    rw [sqsize,sqsize,← critical_eq,← critical_eq] at V
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp V

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
