module

public import MandelbrotArea.RimReturnPlaneBridgeSelect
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
# Univalent intermediate sections of a first entry chart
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

/-- Follow the first entry disk up to time j, stopping before
the center lands on zero. -/
@[expose] public def sectionAt (c : ℂ) (k j : ℕ) (G : ℂ → ℂ) (z : ℂ) :=
  (quad c)^[j] (c+critical k c^2*G z)

public lemma slice (s : InfiniteReturns c) (w : Marker c k n G p v K) (g : j < n) :
    Univalent.Sheet (sectionAt c k j G) ∧ 0 ∉ sectionAt c k j G '' ball 0 1 ∧
    sectionAt c k j G p = critical j c ∧
    deriv (sectionAt c k j G) p = dyn c j * (critical k c ^ 2 * deriv G p) := by
  have M := mul_ne_zero (s.no_center k) w.nonzero
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro z m
    have P : Differentiable ℂ ((quad c)^[j]) :=
      fun y ↦ (state c y j).2.differentiableAt
    exact (P.analyticAt _).comp (show AnalyticAt ℂ (fun z ↦ c+critical k c^2*G z) z from
      analyticAt_const.add (analyticAt_const.mul (w.family.analytic z m)))
  · intro z m y l E
    apply mul_left_cancel₀ M
    rw [← w.maps _ m,← w.maps _ l,show n = n-j+j by omega,iterate_add_apply,iterate_add_apply]
    exact congrArg ((quad c)^[n-j]) E
  · rintro ⟨z,m,E⟩
    have Y : mulAt c (c+critical k c^2*G z) n ≠ 0 :=
      left_ne_zero_of_mul (by rw [w.velocity (mem_ball_zero_iff.mp m)]; exact M)
    exact point_nonzero Y j g E
  · rw [sectionAt,w.zero,mul_zero,add_zero,critical_eq]
  · have m := mem_ball_zero_iff.mpr w.inside
    have H := ((state c (c+critical k c^2*G p) j).2.comp p
      ((((w.family.analytic p m).differentiableAt.hasDerivAt).const_mul (critical k c^2)).const_add c)).deriv
    rw [w.zero,mul_zero,add_zero] at H
    exact H

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
