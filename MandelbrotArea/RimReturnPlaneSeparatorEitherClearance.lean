module

public import MandelbrotArea.RimReturnPlaneSeparatorFirstClearance
public import MandelbrotArea.RimReturnPlaneSeparatorLaterClearance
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
# Center distance using either endpoint of a close pair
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

/-- A close pair with either derivative bounded below gives a
common interval of center clearance. -/
public theorem either_clearance (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (a : 0 < β) (q : β < 1) (N : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ}, Shielded c k B → i < j → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      η ≤ max ‖dyn c (i+1)‖ ‖dyn c (j+1)‖ →
      dist (critical i c) (critical j c) ≤ d*‖critical k c‖ →
      β*proximity c j ≤ proximity c (k+N*(k+1-j)) := by
  obtain ⟨d,θ,p,o,F⟩ := later_clearance s f b t e a q N
  obtain ⟨r,m,G⟩ := first_clearance s f b t (lt_min o e) a q N
  refine ⟨min d r,lt_min p m,?_⟩
  intro k i j y I J V X E W
  have R := norm_nonneg (critical k c)
  by_cases Z : min θ η ≤ ‖dyn c (i+1)‖
  · have H := G y I J V X Z (W.trans (mul_le_mul_of_nonneg_right (min_le_right ..) R))
    exact H.trans (proximity_mono _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left I.le _)) _))
  have L := lt_of_not_ge Z
  have A := (le_max_iff.mp E).resolve_left (L.trans_le (min_le_right ..)).not_ge
  exact F y I.le J X (L.le.trans (min_le_left ..)) A
    (W.trans (mul_le_mul_of_nonneg_right (min_le_left ..) R))

/-- The return index does not need to be specified as a function
of the visit times or of the accuracy. -/
public theorem either_coverage (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (a : 0 < β) (q : β < 1) (N : ℕ)
    (w : ∀ d : ℝ, 0 < d → ∃ k i j, Shielded c k B ∧ i < j ∧ j ≤ k ∧
      ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖critical j c‖ ≤ T*‖critical k c‖ ∧
      η ≤ max ‖dyn c (i+1)‖ ‖dyn c (j+1)‖ ∧
      dist (critical i c) (critical j c) ≤ d*‖critical k c‖ ∧
      proximity c (k+N*(k+1-j)) < β*proximity c j) : Ample c := by
  by_contra f
  obtain ⟨d,p,F⟩ := either_clearance s f b t e a q N
  obtain ⟨k,i,j,y,I,J,V,X,E,W,U⟩ := w d p
  exact U.not_ge (F y I J V X E W)

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
