module

public import MandelbrotArea.RimReturnPlaneDeliveryPull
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
# Uniform neighborhoods in intermediate images of the source disk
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- Distances are measured relative to the actual displacement from the
prefix point. No lower bound for the derivative at index i is required. -/
public theorem lift (Ω : Source c k r R A B δ) (a : i ≤ k)
    (p : 0 < ν) (v : 512*ν ≤ 1) (m : z ∈ ball c (ν*R))
    (b : dist y ((quad c)^[i] z/critical k c) ≤
      dist ((quad c)^[i] z/critical k c) (Moment.point c k i)) :
    ∃ w ∈ ball c ((32*ν)*R), (quad c)^[i] w = critical k c*y := by
  have j := Ω.clear.pos
  have h : 8*dist z c < R := by
    linarith only [mem_ball.mp m,mul_le_mul_of_nonneg_right v j.le,j]
  have d := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    (Ω.injective a) h).1
  rw [← critical_eq,(state c c i).2.deriv] at d
  change dist ((quad c)^[i] z) (critical i c) ≤ 2*dist z c*‖dyn c i‖ at d
  have u : dist (critical k c*y) ((quad c)^[i] z) ≤
      dist ((quad c)^[i] z) (critical i c) := by
    have e := Ω.returns.no_center k
    rwa [← div_le_div_iff_of_pos_right (norm_pos_iff.mpr e),← scale_dist,← scale_dist,
      mul_div_cancel_left₀ _ e]
  have q : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (Ω.returns.nonzero i)
  have w : (32*ν)*R ≤ R := by linarith only [mul_le_mul_of_nonneg_right v j.le,j]
  have K := koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
    ((Ω.injective a).mono (ball_subset_ball w))
  rw [← critical_eq,(state c c i).2.deriv] at K
  apply K
  rw [mem_ball]
  change dist (critical k c*y) (critical i c) < 32*ν*R*‖dyn c i‖/4
  linarith only [dist_triangle (critical k c*y) ((quad c)^[i] z) (critical i c),u,d,
    mul_lt_mul_of_pos_right (mem_ball.mp m) q,mul_pos (mul_pos p j) q]

public lemma size (Ω : Source c k r R A B δ) (a : i ≤ k)
    (v : 512*ν ≤ 1) (m : z ∈ ball c (ν*R)) :
    ‖Moment.point c k i‖ ≤ 2*‖(quad c)^[i] z/critical k c‖ := by
  have j := Ω.clear.pos
  have d : ν*R ≤ R/128 := by linarith only [mul_le_mul_of_nonneg_right v j.le,j]
  rw [Moment.point,norm_div,norm_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (Ω.comparable a (ball_subset_ball d m)).1 (norm_nonneg _)

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
