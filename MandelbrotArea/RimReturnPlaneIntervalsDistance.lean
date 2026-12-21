module

public import MandelbrotArea.RimReturnPlaneIntervalsPath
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
# Bounds in both directions with a single simultaneous response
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

/-- Accumulated weighted errors, indexed by vertices. -/
@[expose] public def paid (c : ℂ) (Y : ℕ → ℂ) : ℕ → ℝ
  | 0 => 0
  | i+1 => defect c Y i

public lemma increments_eq (s : InfiniteReturns c) (F : Y₀ 0 = 0) (i : ℕ) :
    paid c (transform c Y₀) (i+1) - paid c (transform c Y₀) i =
      ‖Y₀ (i+1)-Y₀ i‖ := by
  cases i with
  | zero => rw [paid,paid,sub_zero,initial c F]
  | succ i => rw [paid,paid,defect,add_sub_cancel_left,step s]

/-- The optimal disjoint-interval score is a lower bound for the
error of every trial sequence inside the bound. -/
public theorem necessary (s : InfiniteReturns c) (D : ∀ i ≤ n, ‖Y₀ i‖ ≤ M) :
    variation (gain c M) (n+1) ≤ defect c Y₀ n := by
  have J (i : ℕ) (_ : i < n+1) : ‖recover c Y₀ (i+1) - recover c Y₀ i‖ ≤
      paid c Y₀ (i+1) - paid c Y₀ i := by
    have H := increments_eq s (show recover c Y₀ 0 = 0 by rw [recover]) i
    rw [inverse s] at H
    exact H.ge
  have G := comparison (recover_bound (c:=c) D) J
  rw [paid,paid,sub_zero] at G
  exact G

public lemma paid_le (s : InfiniteReturns c) (F : Y₀ 0 = 0) (p : 0 ≤ V₀ 0)
    (H : ∀ i, ‖Y₀ (i+1)-Y₀ i‖ ≤ V₀ (i+1)-V₀ i) (n : ℕ) :
    paid c (transform c Y₀) n ≤ V₀ n := by
  induction n with
  | zero => rw [paid];exact p
  | succ i ih => linarith only [ih,H i,increments_eq s F i]

/-- Simultaneous converse. A single sequence works for every
horizon, losing at most two in the bound and the error. -/
public theorem sufficient (s : InfiniteReturns c) (m : 0 ≤ M) :
    ∃ Y : ℕ → ℂ, (∀ i, ‖Y i‖ ≤ 2*M) ∧
      ∀ n, defect c Y n ≤ 2*variation (gain c M) (n+1) := by
  obtain ⟨f,D,H⟩ := selection (partialSum c)
    (fun i ↦ mul_nonneg m (endpoint_nonnegative c i))
  have F : f 0 = 0 := by simpa [partialSum,endpoint] using D 0
  refine ⟨transform c f,fun i ↦ transform_bound s ?_,fun n ↦ ?_⟩
  · rw [mul_assoc]
    exact D _
  have A := paid_le (V₀:=fun i ↦ 2*variation (gain c M) i) s F
    (mul_nonneg (by norm_num) (nonneg ..)) (fun i ↦ by rw [← mul_sub];exact H i) (n+1)
  rw [paid] at A
  exact A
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
