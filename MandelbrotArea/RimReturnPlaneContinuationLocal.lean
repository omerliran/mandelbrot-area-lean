module

public import MandelbrotArea.RimReturnPlaneContinuationLanding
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
# From the frontier to uniformly controlled landings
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


open Survivor
variable {σ₀ : ι → ℕ}

/-- In a fixed neighborhood, all frontier points give uniformly liftable,
bounded derivative returns with the same clearance. -/
public lemma local_landings (L : Ultrafilter ι) (s : InfiniteReturns c)
    (e : o ∈ places (L:Filter ι) c κ₀)
    (f : PathBarrier (L:Filter ι) c κ₀ σ₀ α S W) (a : 0 < α) :
    ∃ d : ℝ, 0 < d ∧ d ≤ ‖o‖ ∧ ∀ z ∈ ball o (d/128),
      z ∈ Reach.clear (L:Filter ι) c κ₀ → z ∈ frontier W → ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ i in (L:Filter ι), ∃ x y : ℂ, dist x z ≤ ρ ∧ dist y z ≤ ρ ∧
        landing c (critical (κ₀ i) c) d (Real.sqrt α) x y := by
  obtain ⟨R,p,H⟩ := e.2
  obtain ⟨t,j,u⟩ := e.1
  let d := min (R/2) t
  have P : 0 < d := lt_min (half_pos p) j
  have D : 2*d ≤ R := by linarith only [show d ≤ R/2 from min_le_left _ _]
  refine ⟨d,P,(min_le_right _ _).trans u.exists.choose_spec.1,?_⟩
  intro z i g k ρ r
  have A := f.backtrack L s a g k (empty_subset W) isCompact_empty
    (lt_min r P) (by positivity : 0 < 2*d)
  filter_upwards [A,H _ (Real.sqrt_pos_of_pos a)] with v J E
  obtain ⟨x,n,⟨X,N,Y,_,_,V⟩,Q⟩ := J
  let U := critical (κ₀ v) c
  let y := (quad c)^[n] x
  have I : U ≠ 0 := s.no_center _
  have T := norm_pos_iff.mpr I
  have B : closedBall (U*z) (‖U‖*min ρ d) ⊆ closedBall (U*o) (‖U‖*R) := by
    apply closedBall_subset_closedBall'
    rw [dilate,←mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [mem_ball.mp i,min_le_right ρ d]) T.le
  obtain ⟨G,F,b⟩ := E x n N (B X) (B Y) V
  have G₁ := recenter F (z:=y) (mul_pos T (by positivity : 0 < 2*d))
    (by change ‖U‖*(2*d)+dist y y ≤ ‖U‖*R
        rw [dist_self,add_zero];exact mul_le_mul_of_nonneg_left D T.le)
  have M (x : ℂ) (b : x ∈ closedBall (U*z) (‖U‖*min ρ d)) : dist (x/U) z ≤ ρ := by
    rw [Plane.shifted I,div_le_iff₀ T,mul_comm ρ]
    exact (mem_closedBall.mp b).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) T.le)
  refine ⟨x/U,y/U,M _ X,M _ Y,n,N,?_⟩
  change Avoid c U (U*(x/U)) n _ ∧ ‖deriv ((quad c)^[n]) (U*(x/U))‖ < 10^20 ∧
    ∃ g, Lift c g (U*(y/U)) n (‖U‖*(2*d)) ∧ g (U*(y/U)) = U*(x/U)
  rw [mul_div_cancel₀ _ I,mul_div_cancel₀ _ I]
  exact ⟨V,lt_of_not_ge fun j ↦ Q ⟨j,G,G₁,b⟩,G,G₁,b⟩

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
