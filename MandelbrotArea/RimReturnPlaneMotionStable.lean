module

public import MandelbrotArea.RimReturnPlaneMotionTube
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
# Cost on the parameter scale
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

variable {Z₁ : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ → ℂ}

/-- The intersection derivative costs a constant depending only on
the phase radius, height and chosen length, even for very small
parameter disks. -/
public theorem stable_cost (p : 0 < r) (w : r ≤ 1) (m : 2 ≤ M)
    (e : 0 < R) (u : a ∈ closedBall c R)
    (h : ∀ b ∈ ball c (2*R), ∀ z ∈ closedBall (1:ℂ) (2*r), ‖Φ b z‖ ≤ M)
    (q : ∀ b ∈ ball c (2*R), Z₁ 0 b = 1)
    (s : ∀ b ∈ ball c (2*R), ∀ j, Z₁ (j+1) b = Φ b (Z₁ j b))
    (t : ∀ j, AnalyticOnNhd ℂ (Z₁ j) (ball c (2*R)))
    (g : ∀ i ≤ n, dist (Z₁ i a) 1 ≤ r)
    (v : AnalyticOnNhd ℂ Y (ball c (2*R)))
    (l₀ : ∀ b ∈ ball c (2*R), dist (Y b) 1 ≤ r/4) :
    R * ‖deriv (fun b ↦ Z₁ n b - Y b) a‖ ≤ 8*M/(r/(2*M))^n := by
  have m₀ : 0 < M := by linarith
  let d := r/(2*M)
  have d₀ : 0 < d := by unfold d; positivity
  have d₁ : d ≤ 1 := (div_le_one (by positivity : 0 < 2*M)).mpr (by linarith)
  have S : ball a (d^n*R) ⊆ ball c (2*R) :=
    ball_subset_ball' (by
      linarith only [mem_closedBall.mp u, dist_comm a c,
        mul_le_mul_of_nonneg_right (pow_le_one₀ d₀.le d₁ (n:=n)) e.le])
  have H : ∀ b ∈ ball a (d^n*R), ‖Z₁ n b - Y b‖ ≤ 2*M := by
    intro b o
    have X := l₀ b (S o)
    have N := dist_triangle (Y b) 1 0
    rw [dist_zero_right,dist_zero_right,norm_one] at N
    linarith only [norm_sub_le (Z₁ n b) (Y b), stable_tube p w m e u h q s t g b o,N,X,w,m]
  have D : 0 < d^n*R := by positivity
  have C := half_derivative D (((t n).fun_sub v).mono S) H
    (mem_closedBall_self (half_pos D).le)
  apply (mul_le_mul_of_nonneg_left C e.le).trans
  change R * _ ≤ 8*M/d^n
  exact le_of_eq (by field_simp; ring)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
