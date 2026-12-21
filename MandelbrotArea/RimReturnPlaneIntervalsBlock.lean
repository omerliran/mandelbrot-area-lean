module

public import MandelbrotArea.RimReturnPlaneIntervalsDistance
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
# Absolute and signed masses of interval families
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

/-- Absolute mass before vertex i and on an interval [i,j). -/
@[expose] public def length (c : ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, ‖dyn c j‖⁻¹

@[expose] public def mass (c : ℂ) (t : ℕ × ℕ) :=
  length c t.2 - length c t.1

@[expose] public def signed (c : ℂ) (t : ℕ × ℕ) :=
  ‖partialSum c t.2 - partialSum c t.1‖

@[expose] public def ends (c : ℂ) (t : ℕ × ℕ) :=
  endpoint c t.1 + endpoint c t.2

public lemma gain_eq (c : ℂ) (M : ℝ) (t : ℕ × ℕ) :
    gain c M t = signed c t - M*ends c t := by
  unfold gain score signed ends
  rw [mul_add]

public lemma ends_nonnegative (c : ℂ) (t : ℕ × ℕ) : 0 ≤ ends c t :=
  add_nonneg (endpoint_nonnegative ..) (endpoint_nonnegative ..)

public lemma length_step (c : ℂ) (i : ℕ) :
    length c (i+1) = length c i + ‖dyn c i‖⁻¹ := Finset.sum_range_succ ..

public lemma cumulative (c : ℂ) : Monotone (length c) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [length_step]
  exact le_add_of_nonneg_right (by positivity)

public lemma increment_bound (c : ℂ) (h : i ≤ j) :
    ‖partialSum c j - partialSum c i‖ ≤ length c j - length c i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have T := norm_sub_le_norm_sub_add_norm_sub
      (partialSum c (j+1)) (partialSum c j) (partialSum c i)
    rw [partialSum_step,add_sub_cancel_left,norm_inv] at T
    rw [partialSum_step,length_step]
    linarith only [ih,T]

public lemma mass_bound (c : ℂ) (A : Separate (n+1) I₂) :
    ∑ t ∈ I₂, mass c t ≤ weights c n := by
  have H := disjoint_sum (g₀:=mass c) A (cumulative c) (fun _ _ ↦ le_rfl)
  rw [show length c 0 = 0 by simp [length],sub_zero] at H
  exact H

public lemma signed_bound (c : ℂ) (A : Separate (n+1) I₂) :
    ∑ t ∈ I₂, signed c t ≤ weights c n :=
  (Finset.sum_le_sum (fun t a ↦ increment_bound c (A.bounds t a).1.le)).trans (mass_bound c A)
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
