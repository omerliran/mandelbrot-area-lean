module

public import MandelbrotArea.RimReturnPlaneIntervalsPointwise
public import MandelbrotArea.RimReturnPlaneIntervalsCriterion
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
# A single interval inequality is equivalent to uniform approximation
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

/-- Interpolate the partial sums with the clock ε W / 2. This
removes the need to guess an approximate solution of the recurrence. -/
public theorem uniform_iff (s : InfiniteReturns c) : Approximate c ↔ Individual c := by
  refine ⟨individual s,?_⟩
  intro h ε e
  obtain ⟨M,m,H⟩ := h _ (half_pos e)
  obtain ⟨f,D,Q⟩ := complex (S₀:=fun i ↦ partialSum c (i+1))
    (R₀:=fun i ↦ M*endpoint c (i+1)) (V₀:=fun i ↦ ε/2*weights c i)
    (ordered_to_all (half_pos e).le H)
  let g := fun i ↦ f (i-1)
  refine ⟨2*M,by linarith only [m],transform c g,fun i ↦ transform_bound s ?_,?_⟩
  · rw [mul_assoc]
    exact D i
  intro i
  have p := norm_pos_iff.mpr (s.nonzero (i+1))
  apply le_of_mul_le_mul_right _ (inv_pos.mpr p)
  rw [step s]
  have K := Q i (i+1)
  rw [abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (weights_mono c (Nat.le_succ i)) (half_pos e).le)),weights_step] at K
  change ‖f (i+1)-f i‖ ≤ _
  linarith only [K]

public theorem of_individual (s : InfiniteReturns c) (h : Individual c) : Cancellation c :=
  cancel_of_mean s (of_approximate s ((uniform_iff s).mpr h))

/-- One interval with negligible endpoint weights exists at every
tolerance if uniform approximation fails. No assumption on centers. -/
public theorem failure (s : InfiniteReturns c) (h : ¬ Approximate c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℝ, 1 ≤ M → ∃ i j : ℕ, i < j ∧
      M*ends c (i+1,j+1)+ε*mass c (i+1,j+1) < signed c (i+1,j+1) := by
  rw [uniform_iff s,Individual] at h
  push Not at h
  obtain ⟨ε,e,H⟩ := h
  refine ⟨ε,e,?_⟩
  intro M m
  obtain ⟨i,j,I,Y⟩ := H M m
  refine ⟨i,j,?_,Y⟩
  apply lt_of_le_of_ne I
  rintro rfl
  have T := mul_nonneg (zero_le_one.trans m) (ends_nonnegative c (i+1,i+1))
  simp only [mass,signed,sub_self,norm_zero,mul_zero,add_zero] at Y
  exact Y.not_ge T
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
