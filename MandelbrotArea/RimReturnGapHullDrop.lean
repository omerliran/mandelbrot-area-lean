module

public import MandelbrotArea.RimReturnGapHullBound
public import MandelbrotArea.RescaleFreeDrop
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
# A change over two periods forces inaccessible phase preimages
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
namespace PhaseHull
open Rescaling Rescaling.Span Rescaling.Growth Preimages PhaseTube Envelope
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

/-- A fixed improvement over a window of length at most the period forces
a preimage that cannot be enclosed from the critical value. -/
public theorem forced (p : 0 < δ) (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ {T η : ℝ}, 1 ≤ T → 0 < η → η ≤ 1 →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
          ∃ y : ℂ, (∃ j ≤ m, (quad c)^[j] y = 0) ∧ dist y c ≤ A*‖critical n c‖^2 ∧
            ∀ S : Set ℂ, Frame c n ‖critical n c‖ T η S → y ∉ solid S := by
  obtain ⟨C,l,H⟩ := free_drop p b
  refine ⟨C^2,one_le_pow₀ l,?_⟩
  intro c s f T η t q u
  obtain ⟨K,v,F⟩ := lifted b t q u (one_pos.trans_le l)
  filter_upwards [H s f K v] with n W
  intro m h g r
  obtain ⟨z,j,e,x,y,_,J⟩ := W h g r
  refine ⟨quad c z,⟨j,e,by rwa [iterate_succ_apply] at x⟩,?_,
    fun S w i ↦ J.not_ge (F s h w i (e.trans g) x y)⟩
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) y _

public theorem covered (p : 0 < δ) (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∉ attracting →
      ∀ {T η : ℝ}, 1 ≤ T → 0 < η → η ≤ 1 →
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1+δ)*proximity c (n+1+m) ≤ proximity c n ∧
          ∀ y : ℂ, (∃ j ≤ m, (quad c)^[j] y = 0) → dist y c ≤ A*‖critical n c‖^2 →
            ∃ S : Set ℂ, Frame c n ‖critical n c‖ T η S ∧ y ∈ solid S) → Ample c := by
  obtain ⟨A,a,H⟩ := forced p b
  refine ⟨A,a,?_⟩
  intro c s T η t q u N
  by_contra f
  obtain ⟨n,⟨m,l,h,g,k⟩,v⟩ := (N.and_eventually (H s f t q u)).exists
  obtain ⟨y,e,r,j⟩ := v h l g
  obtain ⟨S,w,v⟩ := k y e r
  exact j S w v

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
