module

public import MandelbrotArea.RimReturnPlaneMotionCompare
public import MandelbrotArea.RimReturnPlaneFlightLand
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
# Continuing a landing through a single phase disk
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

/-- A landing reached by continuing the inverse branch through
a specified point. Distances in the source are measured in units
of the scale divided by the forward derivative. -/
@[expose] public def Landing (c u : ℂ) (n : ℕ) (x : ℂ) (K : ℝ) :=
  ∀ z, (quad c)^[n] z = u*x →
    ∃ w, (quad c)^[n] w = 0 ∧
      dist w z * ‖deriv ((quad c)^[n]) z‖ ≤ K*‖u‖ ∧
      ‖deriv ((quad c)^[n]) w‖ ≤ K*‖deriv ((quad c)^[n]) z‖

public lemma landing_zero (c u : ℂ) (n : ℕ) : Landing c u n 0 1 := by
  intro z e
  rw [mul_zero] at e
  refine ⟨z,e,by simp,by simp⟩

public lemma phase_step (g₀ : Lift c g w n d) (p : 16*dist y w < d) :
    dist (g y) (g w) * ‖deriv ((quad c)^[n]) (g w)‖ ≤ 2*dist y w ∧
    ‖deriv ((quad c)^[n]) (g y)‖ ≤ 2*‖deriv ((quad c)^[n]) (g w)‖ ∧
    ‖deriv ((quad c)^[n]) (g w)‖ ≤ 2*‖deriv ((quad c)^[n]) (g y)‖ := by
  have h := g₀.radius
  have A := (physical_growth g₀.ana g₀.inj
    (show 8*dist y w < d by linarith only [p,h]))
  have S : ball y (d/2) ⊆ ball w d := ball_subset_ball' (by
    linarith only [p,h,dist_comm y w])
  have B := (physical_growth (g₀.ana.mono S) (g₀.inj.mono S)
    (show 8*dist w y < d/2 by rw [dist_comm]; linarith only [p])).2
  have X := g₀.chain (mem_ball_self h)
  have Y := g₀.chain (y:=y) (mem_ball.mpr (by linarith only [p,h]))
  have P := pos_of_mul_pos_right (X.trans_gt one_pos) (norm_nonneg _)
  have Q := pos_of_mul_pos_right (Y.trans_gt one_pos) (norm_nonneg _)
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right A.1 (norm_nonneg (deriv ((quad c)^[n]) (g w)))).trans
    rw [mul_assoc,mul_comm ‖deriv g w‖,X,mul_one]
  · apply le_of_mul_le_mul_right _ P
    rw [mul_assoc,X]
    linarith only [mul_le_mul_of_nonneg_left B (norm_nonneg (deriv ((quad c)^[n]) (g y))),Y]
  · apply le_of_mul_le_mul_right _ Q
    rw [mul_assoc,Y]
    linarith only [mul_le_mul_of_nonneg_left A.2 (norm_nonneg (deriv ((quad c)^[n]) (g w))),X]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
