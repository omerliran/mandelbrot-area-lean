module

public import MandelbrotArea.RimReturnPlaneMotionJump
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
# The critical trajectory reaches the phase boundary at the final step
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

/-- Under the stated boundary motion, every point of the frontier
is an exit at the final time. -/
public theorem last_exit (p : 0 < r)
    (h : ∀ a ∈ closedBall c R, Stretch (Φ a) x (2*r) L M)
    (j : ∀ a ∈ closedBall c R, r + dist (Φ a x) x < L*r)
    (g : ∀ a ∈ sphere c R, θ ≤ dist (Φ a x) x)
    (u : 2*r < L^n*θ)
    (b₀ : ∀ i ≤ n+1, AnalyticOnNhd ℂ (Z₁ i) (closedBall c R))
    (q : ∀ a ∈ closedBall c R, Z₁ 0 a = x)
    (s : ∀ a ∈ closedBall c R, ∀ i, Z₁ (i+1) a = Φ a (Z₁ i a))
    (v : a ∈ frontier (confined c x R r (n+1) Z₁)) :
    dist (Z₁ (n+1) a) x = r := by
  obtain ⟨E,Y⟩ := (confined_closed b₀).closure_subset v.1
  have H := h a E
  have A : dist a c < R := by
    apply (mem_closedBall.mp E).lt_of_ne
    intro e
    have F := first_jump (Y₁:=fun i ↦ Z₁ i a) p H (s a E) Y
    have G : Z₁ 1 a = Φ a x := (s a E 0).trans (congrArg _ (q a E))
    rw [G,q a E] at F
    exact u.not_ge ((mul_le_mul_of_nonneg_left (g a (mem_sphere.mpr e))
      (pow_nonneg (zero_lt_one.trans H.factor).le n)).trans F)
  apply (Y _ le_rfl).eq_or_lt.resolve_right
  intro e
  apply v.2 (confined_interior b₀ A ?_)
  intro i l
  rcases l.eq_or_lt with j₀|k₀
  · rwa [j₀]
  apply earlier_inside p H (j a E) (Y _ l)
  rw [← s a E]
  exact Y _ k₀

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
