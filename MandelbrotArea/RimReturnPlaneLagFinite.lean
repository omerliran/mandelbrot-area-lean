module

public import MandelbrotArea.RimReturnPlaneLagBounded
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
# Finite expansion tests with a prefix count or a time margin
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

/-- Count only through the first visit. No derivative lower bound
is part of the hypothesis. -/
public theorem prefix_count (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < R) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃k i j : ℕ⦄, Shielded c k B → i < j → j ≤ k →
      ‖Moment.point c k i‖ ≤ T →
      (Moment.visits c k i (Moment.point c k i) R).card ≤ N →
      dist (Moment.point c k j) (Moment.point c k i) ≤ δ →
      (1+δ)*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  obtain ⟨r,η,M,a,v,H⟩ := prefix_floor b t p N
  obtain ⟨d,q,U⟩ := bounded_expansion s b (show 1 ≤ T+1 by linarith) v a M
  refine ⟨_,lt_min q one_pos,?_⟩
  intro k i j w f g l W P
  obtain ⟨F,Y⟩ := H s w (f.le.trans g) l W
  have B₀ := Y i (mem_visits.mpr ⟨f.le.trans g,(dist_self _).le.trans a.le⟩)
  have J := post_size (mem_visits.mpr ⟨g,P⟩) l (min_le_right d 1)
  refine (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left _ _) 1)
    (norm_nonneg _)).trans (U w ?_ F)
  exact ⟨f,g,B₀,l.trans (le_add_of_nonneg_right zero_le_one),J,P.trans (min_le_left ..)⟩

/-- A fixed time margin at the first strong visit replaces the count.
All later visits through k are eligible as the second visit. -/
public theorem margin (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (u : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃k i j : ℕ⦄, Shielded c k B → i < j → j ≤ k →
      ‖Moment.point c k i‖ ≤ T → η ≤ ‖dyn c (i+1)‖ →
      (u+1)*(i+1) ≤ u*(k+1) →
      dist (Moment.point c k j) (Moment.point c k i) ≤ δ →
      (1+δ)*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  obtain ⟨R,_,N,p,_,H⟩ := local_count b t e u
  obtain ⟨d,q,F⟩ := prefix_count s b t p N
  refine ⟨d,q,?_⟩
  intro k i j w f g l a m
  exact F w f g l (H s w (f.le.trans g) (FlightInterior.Interior.of_mul m) a l).1

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
