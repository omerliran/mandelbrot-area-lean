module

public import MandelbrotArea.SurgeryRootFloorHalfExplicit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Explicit cutoff for earlier derivatives and a barrier in the absence of coverage
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

public theorem retreat_explicit (m : ℕ) : Retreat 516 m := by
  refine Retreat.iterate ?_ (by norm_num : (1:ℝ) ≤ 516) m
  intro δ p v
  simpa only [pow_one] using half_explicit p v

/-- At late times with the given prefix and count, both bad alternatives
for the last point have been eliminated unless coverage holds. -/
public theorem prefix_barrier (b k : ℕ) (a : 1 ≤ K) (p : 0 < η) :
    ∃ γ B : ℝ, 0 < γ ∧ γ ≤ 1/4 ∧ 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ∀ t : ℕ, n+1 ≤ b*t →
      (∀ i < t, (1-γ)*‖critical n c‖ ≤ ‖critical i c‖) →
      (slowFailures c n t η (516^(k+1+b))).card ≤ k →
      γ ≤ 2*scaleCost*‖dyn c (n+1)‖ ∧ Shielded c n B := by
  obtain ⟨γ,u,v,H⟩ := prefix_eventual (by norm_num : (1:ℝ) ≤ 516)
    retreat_explicit b k K p
  refine ⟨γ,2*K/γ,u,v,(le_div_iff₀ u).mpr (by linarith only [v,a]),?_⟩
  intro c s f
  filter_upwards [H s f] with n G
  intro e t l y m
  rw [pow_add] at m
  have X := G e t l y m
  have w : γ ≤ 1 := by linarith only [v]
  exact ⟨(disk_protection s w X).1,disk_shield s u w e X⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
