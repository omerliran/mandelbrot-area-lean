module

public import MandelbrotArea.RimReturnPlaneDuoChoose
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
# Local action of the analytic return limit on the limiting posts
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

public lemma lag_action (s : InfiniteReturns c) :
    lagMap c k i j (Moment.point c k n - Moment.point c k i) + Moment.point c k i =
      Moment.point c k (j-i+n) := by
  rw [Moment.point,Moment.point,Moment.point,← sub_div,lag_step s,← add_div,
    sub_add_cancel,critical_eq,← iterate_add_apply,← critical_eq]

variable {σ₀ : ι → ℕ}

/-- Local forward invariance under the centered analytic limit. The full
orbit is required here, since the time shift can exceed the prefix. -/
public theorem forward (s : InfiniteReturns c)
    (u : Tendsto (fun i ↦ Moment.point c (κ₀ i) (ν₀ i)) l (𝓝 x))
    (g : Regular l (fun i ↦ lagMap c (κ₀ i) (ν₀ i) (σ₀ i)) G (z-x))
    (m : z ∈ postLimit l c κ₀) :
    G (z-x)+x ∈ postLimit l c κ₀ := by
  intro ε p
  obtain ⟨P,a,Q,b,V⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp g _ (half_pos p))
  obtain ⟨d,e,H⟩ := Metric.mem_nhds_iff.mp b
  filter_upwards [a,m _ (half_pos e),Metric.tendsto_nhds.mp u _ (lt_min (half_pos e)
    (half_pos p))] with i f n y
  obtain ⟨j,t⟩ := n
  have q : Q (Moment.point c (κ₀ i) j - Moment.point c (κ₀ i) (ν₀ i)) := by
    apply H
    apply mem_ball.mpr
    refine (dist_sub_sub_le _ _ _ _).trans_lt ?_
    change dist (Moment.point c (κ₀ i) j) z ≤ d/2 at t
    linarith only [t,y.trans_le (min_le_left _ _)]
  have E : dist (lagMap c (κ₀ i) (ν₀ i) (σ₀ i)
      (Moment.point c (κ₀ i) j-Moment.point c (κ₀ i) (ν₀ i))) (G (z-x)) < ε/2 := V f q
  refine ⟨σ₀ i-ν₀ i+j,?_⟩
  change dist (Moment.point c (κ₀ i) (σ₀ i-ν₀ i+j)) _ ≤ ε
  rw [← lag_action s]
  refine (dist_add_add_le _ _ _ _).trans ?_
  linarith only [E,y.trans_le (min_le_right _ _)]

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
