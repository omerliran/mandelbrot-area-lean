module

public import MandelbrotArea.RimReturnPlaneDuoLonger
public import MandelbrotArea.RescaleFreeCrossing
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
# A late center separates the marked visits in parameter space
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
/-- A center just past the cleared prefix forces a visible relative
gap between the two marked visits at that parameter. -/
public theorem visible (u : Schottky.clear c R (n+1)) (p : 0 ≤ r)
    (v : Punctures.Core c R r D H) (a₀ : a ∈ closedBall c r)
    (b₀ : 1 ≤ K) (f : i < j) (l : j ≤ n)
    (s : ∀ d, d+i ≤ n → ∀ z, (quad c)^[d] z = 0 →
      ‖critical i c‖ ≤ K*dist (critical i c) z)
    (e : n < m) (w : m ≤ n+(j-i)) (z : critical m a = 0) :
    ‖critical i a‖ ≤ Punctures.cost H K * dist (critical i a) (critical j a) := by
  obtain ⟨d,h⟩ : ∃ d : ℕ, m = d+1+j := ⟨m-j-1,by omega⟩
  have g : (quad a)^[d+1] (critical j a) = 0 := by
    rw [critical_eq,← iterate_add_apply,← critical_eq,← h,z]
  obtain ⟨Z,q,t⟩ := Punctures.extend u (v.inside a₀) (by omega) g
  have nonzero : ∀ x ∈ ball c R, critical i x - Z x ≠ 0 := by
    intro x y
    apply sub_ne_zero.mpr
    intro eq
    apply u x y (d+1+i) (by omega)
    rw [critical_eq,iterate_add_apply,← critical_eq,eq,q.ends _ y]
  have A : AnalyticOnNhd ℂ (critical i) (ball c R) :=
    fun x _ ↦ (critical_entire i).analyticAt x
  have G := mem_closedBall_self (x:=c) p
  have M := Rescaling.carry v G a₀ b₀ A (A.fun_sub q.ana)
    (fun x y ↦ u x y i (by omega)) nonzero (by
      intro x y E
      apply q.nonzero u (by omega) x y
      exact sub_eq_self.mp E.symm)
  have F := s (d+1) (by omega) _ (q.ends _ (v.inside G))
  rw [dist_eq_norm] at F
  rw [dist_eq_norm,← t]
  exact M.upper F

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
