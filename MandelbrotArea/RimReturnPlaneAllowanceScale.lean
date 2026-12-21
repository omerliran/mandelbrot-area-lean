module

public import MandelbrotArea.RimReturnPlaneAllowanceEstimate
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
# Rescale the interval inequality with two derivative moments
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

/-- A weight for each vertex, measured against the phase slope.
The two moments will multiply the cross term and quadratic term. -/
public structure Fits (c : ℂ) (k n : ℕ) (C : ℝ) (T : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ T i
  first : ‖critical k c‖^2 * amount c T (n+1) ≤ C
  second : ‖critical k c‖^2 * chargeSum c T n ≤ C

/-- Each disjoint collection may use one unit of error in total
plus a deduction at each end of each interval. -/
@[expose] public def Controls (c : ℂ) (n : ℕ) (Q : ℝ) (T : ℕ → ℝ) : Prop :=
  ∀ I, Separate (n+1) I → (∑ t ∈ I, signed c t) ≤
    Q*(1+∑ t ∈ I, (lag T t.1+lag T t.2))

public lemma lag_scale (T : ℕ → ℝ) (X : ℝ) (i : ℕ) :
    lag (fun n ↦ X*T n) i = X*lag T i := by
  cases i <;> simp [lag]

public lemma amount_scale (c : ℂ) (T : ℕ → ℝ) (X : ℝ) (n : ℕ) :
    amount c (fun i ↦ X*T i) n = X*amount c T n := by
  rw [amount,amount,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold ratio
  ring

public lemma charge_scale (c : ℂ) (T : ℕ → ℝ) (X : ℝ) (n : ℕ) :
    chargeSum c (fun i ↦ X*T i) n = X^2*chargeSum c T n := by
  rw [chargeSum,chargeSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold ratio
  ring

public lemma variation_scale (p : ∀ i, 0 ≤ T₀ i)
    (h : Controls c n K T₀) (q : 0 ≤ R) (w : R*K ≤ X) :
    variation (difference c R (fun i ↦ X*T₀ i)) (n+1) ≤ X := by
  apply upper
  intro I A
  have P (i : ℕ) : 0 ≤ lag T₀ i := by cases i <;> simp [lag,p]
  have G := mul_le_mul_of_nonneg_left (h I A) q
  have B := mul_le_mul_of_nonneg_right w (add_nonneg zero_le_one
    (Finset.sum_nonneg (s:=I) (fun t _ ↦ add_nonneg (P t.1) (P t.2))))
  simp only [difference,lag_scale,← mul_add,Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [G,B]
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
