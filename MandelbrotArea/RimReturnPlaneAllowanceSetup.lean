module

public import MandelbrotArea.RimReturnPlaneIntervalsUniform
public import MandelbrotArea.RimReturnPlaneIntervalsExtract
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
# Independent radii for the signed sums at each vertex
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

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

/-- Radii assigned separately at each time, in the source plane.
Vertex zero before the initial discrepancy is fixed at zero. -/
@[expose] public def lag (T : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => T i

/-- The cost on each interval at a given parameter radius R. -/
@[expose] public def difference (c : ℂ) (R : ℝ) (T : ℕ → ℝ) (t : ℕ × ℕ) :=
  R*signed c t - (lag T t.1 + lag T t.2)

/-- Total relative displacement allowed at a given visit. -/
@[expose] public def ratio (c : ℂ) (T : ℕ → ℝ) (i : ℕ) :=
  T i*‖dyn c i‖/‖critical i c‖

@[expose] public def amount (c : ℂ) (T : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ratio c T i

@[expose] public def chargeSum (c : ℂ) (T : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, T i*ratio c T i

public lemma comparison_radius (h : dist a c ≤ R) (T : ℕ → ℝ) (n : ℕ) :
    variation (score (fun i ↦ (a-c)*partialSum c i) (lag T)) n ≤
      variation (difference c R T) n := by
  apply upper
  intro I y
  apply le_trans _ (lower y _)
  apply Finset.sum_le_sum
  intro t _
  unfold score difference signed
  rw [← mul_sub,norm_mul,← dist_eq_norm]
  exact sub_le_sub (mul_le_mul_of_nonneg_right h (norm_nonneg _)) le_rfl

public lemma ratio_nonnegative (c : ℂ) (h : ∀ i, 0 ≤ T₀ i) (i : ℕ) :
    0 ≤ ratio c T₀ i := div_nonneg (mul_nonneg (h i) (norm_nonneg _)) (norm_nonneg _)

public lemma amount_mono (c : ℂ) (h : ∀ i, 0 ≤ T₀ i) : Monotone (amount c T₀) :=
  fun _ _ l ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    (fun i _ _ ↦ ratio_nonnegative c h i)

public lemma charge_mono (c : ℂ) (h : ∀ i, 0 ≤ T₀ i) : Monotone (chargeSum c T₀) :=
  fun _ _ l ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    (fun i _ _ ↦ mul_nonneg (h i) (ratio_nonnegative c h i))

public lemma charge_le (h : ∀ i, 0 ≤ T₀ i) (v : ∀ i < n, T₀ i ≤ X) :
    chargeSum c T₀ n ≤ X*amount c T₀ n := by
  rw [chargeSum,amount,Finset.mul_sum]
  exact Finset.sum_le_sum fun i y ↦
    mul_le_mul_of_nonneg_right (v i (Finset.mem_range.mp y)) (ratio_nonnegative c h i)

public lemma ratio_le (c : ℂ) (h : ∀ i, 0 ≤ T₀ i) (I : i ≤ n) :
    ratio c T₀ i ≤ amount c T₀ (n+1) :=
  Finset.single_le_sum (f:=ratio c T₀) (fun j _ ↦ ratio_nonnegative c h j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le I))
end Allowance
end Intervals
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
