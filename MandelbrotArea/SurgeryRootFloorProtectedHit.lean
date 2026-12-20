module

public import MandelbrotArea.SurgeryRootFloorProtectedDrop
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
# Producing an attracting component from a close protected contact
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

/-- When short returns respect the initial radial floor, a near
contact with a protected branch forces a parameter component beyond
the prefix. There is no floor imposed at intermediate times. -/
public theorem protected_hit (b : ℕ) (K : ℝ) (u : 0 < δ) :
    ∃ α D : ℝ, 0 < α ∧ α ≤ δ/2 ∧ 0 < D ∧
      ∀ {c : ℂ} {t l k : ℕ} {r d : ℝ} {g : ℂ → ℂ} {z : ℂ},
        c ∉ attracting → 0 < r → l+1 ≤ b*t →
        (∀ i < t, r ≤ ‖critical i c‖) → r*‖dyn c l‖ ≤ K →
        Hit c l k d g z → d ≤ α*r →
        δ*r ≤ ‖critical k c‖ → ‖critical k c‖ ≤ 2*r →
        Backward.Inverse c (critical k c) c k (δ*r) →
        ∃ U : ↑components, t < period U ∧ period U ≤ l-k ∧ score c U ≤ D := by
  have o := zero_lt_one.trans_le Span.scale_one
  obtain ⟨C,D,A,p,H⟩ := forward_fraction b (le_max_left 1 (256*scaleCost*K/δ))
  have v := zero_lt_one.trans_le A
  let α := min (δ/2) (δ/(64*scaleCost*C^2))
  have w := (le_div_iff₀' (by positivity : 0 < 64*scaleCost*C^2)).mp
    (show α ≤ δ/(64*scaleCost*C^2) from min_le_right ..)
  have W : α ≤ δ/2 := min_le_left ..
  refine ⟨α,D,by unfold α; positivity,W,p,?_⟩
  intro c t l k r d g z s r₀ T f h F y e q Y
  have G := protected_drop s r₀ A F Y e q
    (by linarith only [mul_le_mul_of_nonneg_right w r₀.le,
      mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 64*scaleCost*C^2)])
  have X := protected_exit s r₀ u F Y e q
    (by linarith only [y,mul_le_mul_of_nonneg_right W r₀.le]) h
  have J := F.prior
  have V : l-k-1+1 = l-k := by omega
  rw [← V]
  refine H s (by omega) ?_ (fun i t ↦ G.trans_le (f i t))
  rw [V]
  exact X.trans (le_max_right ..)

end
end MandelbrotArea.Periods.Surgery.RootFloor
