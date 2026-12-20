module

public import MandelbrotArea.RimReturnPlaneSeparatorFloor
public import MandelbrotArea.RimReturnGapSweepSpace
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
# Lifting a neighborhood of a visit to a small disk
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

open Gap.ContactsAtScale

/-- Lift a disk proportional to the first visit. Its radius
depends on the margin of the hit and the target subdisk only. -/
public theorem room (s : InfiniteReturns c)
    (H : ContactsAtScale.Hit c k m R g v) (l : i+1 = k-m)
    (p : 0 < δ) (o : δ ≤ 1-‖v‖) (q : 0 < σ) (h : σ ≤ 1/128)
    (d : dist z (critical i c) < min 1 (σ*δ^2/192)*‖critical i c‖) :
    z ≠ 0 ∧ ∃ w ∈ Renorm.disk, ‖w‖ < σ ∧ g w = quad c z := by
  have r := norm_pos_iff.mpr (s.no_center i)
  have j := d.trans_le (mul_le_of_le_one_left r.le (min_le_left ..))
  refine ⟨fun a ↦ by rw [a,dist_zero_left] at j;exact j.false,?_⟩
  obtain ⟨a,b⟩ := hit_size H l p o
  have Q : ‖z+critical i c‖ ≤ 3*‖critical i c‖ := by
    linarith only [norm_add_le z (critical i c),j,dist_triangle z (critical i c) 0,
      dist_zero_right z,dist_zero_right (critical i c)]
  have J : dist (quad c z) (g 0) < σ*‖deriv g 0‖/64 := by
    rw [a,Sweep.distance]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right Q dist_nonneg)
    have X := mul_lt_mul_of_pos_left
      (d.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) r.le)) r
    linarith only [X,mul_le_mul_of_nonneg_left b q.le]
  obtain ⟨w,t,G⟩ := Susceptibility.tiny_quarter H.chart.ana H.chart.inj
    (by norm_num : ‖(0:ℂ)‖ ≤ 1/128) q h (mem_ball.mpr J)
  have U : ‖0+(σ:ℂ)*w‖ < σ := by
    rw [zero_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg q.le]
    exact mul_lt_of_lt_one_right q (mem_ball_zero_iff.mp t)
  exact ⟨_,mem_ball_zero_iff.mpr (U.trans_le (by linarith only [h])),U,G⟩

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
