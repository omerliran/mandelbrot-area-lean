module

public import MandelbrotArea.RimReturnPlaneMotionFamily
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
# Preserving an expansion margin on a product of disks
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

/-- A uniform margin of expansion at the marked point persists
on smaller disks in both coordinates. -/
public theorem sustained (p : 0 < δ) (q : 0 < r) (b₀ : 0 < M) :
    ∃ d t K : ℝ, 0 < d ∧ d ≤ 1/2 ∧ 0 < t ∧ 2*t ≤ r ∧ 0 < K ∧
      ∀ {Φ : ℂ → ℂ → ℂ} {c x a : ℂ} {R : ℝ},
        LocalFamily Φ c x R r M → 1+2*δ ≤ ‖deriv (Φ c) x‖ → dist a c ≤ d*R →
        Stretch (Φ a) x (2*t) (1+δ) K := by
  let d := min (1/4) (δ/(24*M/r))
  have D : 0 < d := by unfold d; positivity
  have E : d ≤ 1/4 := min_le_left ..
  have F : 24*M/r*d ≤ δ := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  have V := mul_le_mul_of_nonneg_right E q.le
  have G : 2*(d*r/2) ≤ r := by linarith only [V,q]
  refine ⟨d,d*r/2,4*M/r+δ,D,by linarith only [E],by positivity,G,by positivity,?_⟩
  intro Φ c x a R h v w
  have J := h.radius
  have U : a ∈ ball c R := mem_ball.mpr (by
    linarith only [mul_le_mul_of_nonneg_right E J.le,J,w])
  apply stretch_of_slope (by positivity) (by linarith only [p])
    ((h.slices a U).mono (ball_subset_ball G))
    (δ:=δ) (a:=deriv (Φ c) x) (by linarith only [v]) (add_le_add_left h.initial δ)
  intro z Z
  have W := mem_ball.mp Z
  have B := (div_le_iff₀ q).mpr (show dist z x ≤ d*r by linarith only [W])
  have A := (div_le_iff₀ J).mpr w
  rw [← dist_eq_norm]
  apply (h.slope U (mem_ball.mpr (by linarith only [W,V,q] : dist z x < r/2))).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left B (by positivity : 0 ≤ 16*M/r))
    (mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ 8*M/r))).trans
  exact Eq.trans_le (by ring) F

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
