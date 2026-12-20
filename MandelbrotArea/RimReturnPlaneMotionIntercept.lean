module

public import MandelbrotArea.RimReturnPlaneMotionExit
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
# An intersection with holomorphic targets by the minimum modulus principle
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

/-- For a fixed expanding family, the small motion on the outer
circle and a long enough confinement at the center force a meeting
with every holomorphic target in the quarter disk. -/
public theorem intercept (p : 0 < r) (e : 0 < R)
    (h : ∀ a ∈ closedBall c R, Stretch (Φ a) x (2*r) L M)
    (j : ∀ a ∈ closedBall c R, r + dist (Φ a x) x < L*r)
    (g : ∀ a ∈ sphere c R, θ ≤ dist (Φ a x) x)
    (u : 2*r < L^n*θ)
    (b₀ : ∀ i ≤ n+1, AnalyticOnNhd ℂ (Z₁ i) (closedBall c R))
    (q : ∀ a ∈ closedBall c R, Z₁ 0 a = x)
    (s : ∀ a ∈ closedBall c R, ∀ i, Z₁ (i+1) a = Φ a (Z₁ i a))
    (v : ∀ i ≤ n+1, dist (Z₁ i c) x ≤ r/4)
    (y : AnalyticOnNhd ℂ Y (closedBall c R))
    (t : ∀ a ∈ closedBall c R, dist (Y a) x ≤ r/4) :
    ∃ a ∈ closedBall c R, Z₁ (n+1) a = Y a ∧ ∀ i ≤ n+1, dist (Z₁ i a) x ≤ r := by
  let S := confined c x R r (n+1) Z₁
  have K : S ⊆ closedBall c R := fun _ l ↦ l.1
  have P := mem_closedBall_self (x:=c) e.le
  have C : c ∈ S := ⟨P,fun i l ↦ by linarith only [v i l,p]⟩
  have D : AnalyticOnNhd ℂ (fun a ↦ Z₁ (n+1) a - Y a) S :=
    ((b₀ _ le_rfl).fun_sub y).mono K
  have U : ‖Z₁ (n+1) c - Y c‖ < 3*r/4 := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle_right (Z₁ (n+1) c) (Y c) x,t c P,v _ le_rfl,p]
  have V (a) (l : a ∈ frontier S) : 3*r/4 ≤ ‖Z₁ (n+1) a - Y a‖ := by
    have m := last_exit p h j g u b₀ q s l
    have A := t a (K ((confined_closed b₀).closure_subset l.1))
    rw [← dist_eq_norm]
    linarith only [m,A,dist_triangle (Z₁ (n+1) a) (Y a) x]
  obtain ⟨a,⟨l,W⟩,Q⟩ := interior_zero (isBounded_closedBall.subset K) (confined_closed b₀)
    C (by positivity : 0 < 3*r/4) D U V
  exact ⟨a,l,sub_eq_zero.mp Q,W⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
