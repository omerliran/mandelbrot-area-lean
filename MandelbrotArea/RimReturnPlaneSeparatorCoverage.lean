module

public import MandelbrotArea.RimReturnPlaneSeparatorRecurring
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
# Two coverage criteria using the period window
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

/-- A coverage criterion with no timing restriction on the
marked earlier visit. The gain is measured from the longer piece. -/
public theorem coverage (s : InfiniteReturns c) (d₀ : 0 < δ)
    (b : 1 ≤ B) (t : 1 ≤ T) (v : 0 < η)
    (h : ∃ᶠ k in atTop, Shielded c k B ∧ η ≤ ‖dyn c (k+1)‖ ∧
      ∃ i < k, ‖critical i c‖ ≤ T*‖critical k c‖ ∧
        η ≤ ‖dyn c (i+1)‖ ∧
        (1+δ)*proximity c k ≤ proximity c (max i (k-i-1))) : Ample c := by
  by_contra f
  obtain ⟨k,⟨y,z,i,l,p,a,E⟩,H⟩ := (h.and_eventually (larger s f d₀ b t v)).exists
  refine E.not_gt (H i (k-i-1) ⟨by omega,y,?_,a,z⟩)
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))]
  exact p

/-- A test with no assumed earlier visit. The shorter period and
the two strength bounds in a window are supplied by the dynamics. -/
public theorem windows_coverage (s : InfiniteReturns c)
    (b : 1 ≤ B) (v : 0 < η) (N : ℕ)
    (h : ∀ T θ : ℝ, 1 ≤ T → 0 < θ → ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ k in atTop, Shielded c k B ∧ η ≤ ‖dyn c (k+1)‖ ∧
        ∀ i m, Window c (N+1) k i m T θ →
          (1+δ)*proximity c k ≤ proximity c i) : Ample c := by
  by_contra f
  obtain ⟨T,θ,t,p,G⟩ := windows s f b v N
  obtain ⟨δ,q,F⟩ := h T θ t p
  obtain ⟨k,⟨x,y,z⟩,H⟩ := (F.and_eventually (G _ q)).exists
  obtain ⟨i,m,w,a⟩ := H x y
  exact a.not_ge (z _ _ w)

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
