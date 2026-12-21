module

public import MandelbrotArea.RimReturnPlaneRootSum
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
# Summability over the full first-entry preimage family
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- All roots over zero, across all positive times, with no earlier
entry in the disk of radius R and starting within TR of zero. -/
@[expose] public def roots (c : ℂ) (R T : ℝ) : Set (ℂ × ℕ) :=
  {p | 0 < p.2 ∧ (quad c)^[p.2] p.1 = 0 ∧ Backward.Clear c p.1 p.2 R ∧ ‖p.1‖ ≤ T*R}

@[expose] public def weight (c : ℂ) (p : ℂ × ℕ) := (‖mulAt c p.1 p.2‖⁻¹)^2

/-- A uniform area estimate on the entire preimage family, even
when the number and depths of the landings are unbounded. -/
public theorem squares :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {R T : ℝ}, c ∉ attracting → 0 < R → 0 < T →
      Summable (fun p : roots c R T ↦ weight c p.val) ∧
      ∑' p : roots c R T, weight c p.val ≤ C*T^2 := by
  obtain ⟨d,q,_,F⟩ := simultaneous
  refine ⟨64/d^2,by positivity,?_⟩
  intro c R T s r a
  have B (I : Finset (roots c R T)) : ∑ p ∈ I, weight c p.val ≤ 64/d^2*T^2 := by
    have A (p : roots c R T) : DeepHit c p.val.1 p.val.2 (d*R) := by
      obtain ⟨l,w,h,_⟩ := p.property
      exact F (no_short_of_out s _) r l h (by rw [w,norm_zero]; positivity)
    have g := source_sum (I:=I) (Z:=fun p ↦ p.val.1) (N:=fun p ↦ p.val.2) (mul_pos a r)
      (fun p _ ↦ A p) (fun p _ ↦ p.property.2.2.2) (by
        intro p _ u _ v e
        exact ⟨p.property.2.1.trans u.property.2.1.symm,
          fun h ↦ v (Subtype.ext (Prod.ext h e))⟩)
    apply le_of_mul_le_mul_right _ (show 0 < (d*R/4)^2 by positivity)
    apply g.trans
    field_simp
    linarith
  have u : 0 ≤ fun p : roots c R T ↦ weight c p.val := fun _ ↦ sq_nonneg _
  exact ⟨summable_of_sum_le u B,Real.tsum_le_of_sum_le u B⟩
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
