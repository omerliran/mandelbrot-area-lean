module

public import MandelbrotArea.RimReturnPlaneSuffixForecast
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Perturbations with controlled cumulative increments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Suffix
open Gap.ContactsAtScale
variable {β τ₀ : ℝ} {y₀ : ℂ} {G₁ : ℂ → ℂ}
variable {Z₁ X₁ : ℕ → ℂ} {U₀ : ℕ → ℝ}

/-- Increments need only have a bounded primitive and controlled
total variation. The forcing may include errors at arbitrary times. -/
public structure Trace (c : ℂ) (j h : ℕ) (Z₁ X₁ : ℕ → ℂ) (U₀ : ℕ → ℝ)
    (R ε : ℝ) : Prop where
  start : Z₁ j = critical j c + dyn c j*X₁ j
  budget : ‖X₁ j‖ ≤ U₀ j
  step : ∀ i, j ≤ i → i < h →
    Z₁ (i+1) = quad c (Z₁ i)+dyn c (i+1)*(X₁ (i+1)-X₁ i)
  debit : ∀ i, j ≤ i → i < h → ‖X₁ (i+1)-X₁ i‖ ≤ U₀ (i+1)-U₀ i
  height : ∀ i, j ≤ i → i ≤ h → ‖X₁ i‖ ≤ R
  cost : ∀ i, j ≤ i → i ≤ h → ε*U₀ i ≤ R

public lemma forecast_one (c : ℂ) (g : i < n) (x : ℂ) :
    forecast c n (i+1) (quad c x) = forecast c n i x := by
  unfold forecast
  rw [← iterate_succ_apply,show (n-(i+1)).succ=n-i by omega]

public lemma forecast_size (s : InfiniteReturns c)
    (o : ‖x‖ ≤ R) (u : ε*L ≤ R) (D : ‖forecast c i i y-x‖ ≤ ε*L) :
    dist y (critical i c) ≤ 2*R*‖dyn c i‖ := by
  have Y : ‖forecast c i i y‖ ≤ 2*R := by
    linarith only [D,o,u,norm_sub_norm_le (forecast c i i y) x]
  rw [forecast,Nat.sub_self,iterate_zero_apply,norm_div,div_le_iff₀
    (norm_pos_iff.mpr (s.nonzero i))] at Y
  rwa [dist_eq_norm]

public lemma forecast_start (s : InfiniteReturns c) (p : 0 < R) (e : 0 < ε) (v : ε ≤ 1)
    (W : Wide c k j (4096*R/ε)) (T : Trace c j h Z₁ X₁ U₀ R ε)
    (b : j ≤ h) (m : j ≤ n) (u : n ≤ k) :
    ‖forecast c n j (Z₁ j)-X₁ j‖ ≤ ε*U₀ j := by
  have P : dist (Z₁ j) (critical j c) ≤ 8*R*‖dyn c j‖ := by
    rw [T.start,dist_eq_norm,add_sub_cancel_left,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [T.height j le_rfl b,p]) (norm_nonneg _)
  have D := normalized s p e v W le_rfl m u
    (x:=critical j c) (by rw [dist_self];positivity) P
  rw [forecast_zero c m,sub_zero,show (Z₁ j-critical j c)/dyn c j = X₁ j by
    rw [T.start,add_sub_cancel_left,mul_div_cancel_left₀ _ (s.nonzero j)]] at D
  exact D.trans (mul_le_mul_of_nonneg_left T.budget e.le)
end Suffix
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
