module

public import MandelbrotArea.RimReturnGapHullDirections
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
# Projection test for cumulative gains over short period windows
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

@[expose] public def Projects (c y : ℂ) (n : ℕ) (ε : ℝ) :=
  ∀ (u : ℂ) (τ : ℝ), ‖u‖ ≤ 1 → ε ≤ τ → τ ≤ u.re →
    ∃ z : ℂ, (quad c)^[n] z = 0 ∧ |(u*(y-c)/(z-c)).re - τ| < ε

public theorem projections (p : 0 < δ) (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
          ∃ y : ℂ, (∃ j ≤ m, (quad c)^[j] y = 0) ∧ dist y c ≤ A*‖critical n c‖^2 ∧
            Projects c y n ε := by
  obtain ⟨A,a,H⟩ := window p b
  refine ⟨A,a,?_⟩
  intro c s f ε q t
  have X := one_pos.trans_le a
  have Y := one_pos.trans_le b
  let η := min 1 (min (1/(2*B)) (ε/(2*A*B^2)))
  have U : 0 < η := by unfold η;positivity
  have V : 2*B*η ≤ 1 := (le_div_iff₀' (by positivity : 0 < 2*B)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have W : 2*A*B^2*η ≤ ε := (le_div_iff₀' (by positivity : 0 < 2*A*B^2)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [H s f ((one_le_div q).mpr (t.trans a)) U (min_le_left _ _)] with n J
  intro m h l g
  obtain ⟨y,⟨j,w,e⟩,r,Q⟩ := J h l g
  have E : y ≠ c := by
    rintro rfl
    exact LocalSize.no_zero s j ((critical_eq j y).trans e)
  exact ⟨y,⟨j,w,e⟩,r,fun _ _ ↦ dense a b q V U W E r
    (norm_pos_iff.mpr (LocalSize.no_zero s n)) Q (h n le_rfl)⟩

public theorem coverage (p : 0 < δ) (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∉ attracting →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1+δ)*proximity c (n+1+m) ≤ proximity c n ∧
          ∀ y : ℂ, (∃ j ≤ m, (quad c)^[j] y = 0) → dist y c ≤ A*‖critical n c‖^2 →
            ¬Projects c y n ε) → Ample c := by
  obtain ⟨A,a,H⟩ := projections p b
  refine ⟨A,a,?_⟩
  intro c s ε q t N
  by_contra f
  obtain ⟨n,⟨m,l,h,g,k⟩,v⟩ := (N.and_eventually (H s f q t)).exists
  obtain ⟨y,e,r,j⟩ := v h l g
  exact k y e r j

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
