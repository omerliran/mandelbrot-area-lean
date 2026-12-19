module

public import MandelbrotArea.RimReturnExteriorFlow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# The first positive return transports mass with a single defect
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

/-- The time of first return may vary without bound over the source.
Only one copy of the global transfer error contributes. -/
public theorem sweep (e : ‖c‖ ≤ 2) (b : QuadTransfer.Bands.Test.Budget c 0 F X₀)
    (m : MeasurableSet U) (d : U ⊆ ball (0:ℂ) 4) (q : MeasurableSet E) (a : E ⊆ U) :
    (∫ z in E, ‖F z‖) ≤ (∫ z in source c U E, ‖F z‖) + X₀ := by
  obtain ⟨l,r,t,y⟩ := inward c a
  have v := entered c m q
  have u := (mono b.integrable l).trans (pull e b v)
  have j := mono b.integrable r
  rw [add b.integrable (v.diff m) t,exact_mass (a.trans d)] at u
  rw [add b.integrable (v.diff m) y,
    exact_mass (show source c U E ⊆ ball (0:ℂ) 4 from inter_subset_left.trans d)] at j
  linarith only [u,j]

/-- The outer half is the part of the return that has a univalent extension.
No restriction is imposed on the central return in this estimate. -/
public lemma outer (s : Couple c r ε U) (q : MeasurableSet E) (a : E ⊆ U)
    (i : IntegrableOn F (ringSet r U)) (h : AnalyticOnNhd ℂ F (ringSet r U)) :
    r^2*(∫ z in source c U E \ ball 0 (r/2), ‖F z‖) ≤
      262144*volume.real E*(∫ y in ringSet r U, ‖F y‖) := by
  apply s.density q a i h
  exact fun _ m ↦ ⟨m.1.1,le_of_not_gt (fun t ↦ m.2 (mem_ball_zero_iff.mpr t)),first m.1⟩

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
