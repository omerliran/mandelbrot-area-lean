module

public import MandelbrotArea.RimReturnPlaneSurvivorMass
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
# Recurrent orbits avoiding every compact part of the regular set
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- Survival for arbitrarily many visits in every neighborhood.
The avoided compact set is the same for all visits and intervening times. -/
@[expose] public def lives (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (W : Set ℂ) : Set ℂ :=
  {o | ∀ S ⊆ W, IsCompact S → ∀ r : ℝ, 0 < r → ∀ n : ℕ, ∀ᶠ i in l,
    rounds c (physical (critical (κ₀ i) c) S)
      (closedBall (critical (κ₀ i) c*o) (‖critical (κ₀ i) c‖*r)) n}

public theorem survives (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (Reach.clear (L:Filter ι) c κ₀)) :
    Reach.clear (L:Filter ι) c κ₀ \ regularSet (L:Filter ι) (forms c κ₀ Z₀) ⊆
      lives (L:Filter ι) c κ₀ (regularSet (L:Filter ι) (forms c κ₀ Z₀)) := by
  rintro o ⟨o₀,y⟩ S j w R p n
  obtain ⟨ρ,u,a₀⟩ := a o o₀
  let r := min ρ R
  have v := lt_min u p
  obtain ⟨C,A⟩ := BoundedOn.compact w j
  obtain ⟨M,H⟩ := w.isBounded.subset_ball 0
  let D := max 1 M
  have h : 0 < D := one_pos.trans_le (le_max_left _ _)
  have l : S ⊆ ball 0 D := H.trans (ball_subset_ball (le_max_right _ _))
  obtain ⟨X₀,k,X⟩ := T.budgets
  have G := q.mul_const D
  rw [zero_mul] at G
  by_contra i
  apply y
  refine ⟨ball o (r/2),ball_mem_nhds _ (half_pos v),
    ((n:ℝ)*(D^2*π*max 0 C+1))/(r/8)^2,?_⟩
  filter_upwards [A,a₀,Ultrafilter.eventually_not.mpr i,small q o r,
    G.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 4)),k.eventually (ge_mem_nhds zero_lt_one)]
    with i t a₁ f i₀ d₀ x z Z
  have P := norm_pos_iff.mpr (s.no_center (κ₀ i))
  obtain ⟨m₀,j₀,U⟩ := physical_mass (X i).integrable w P h l d₀ t
  refine Delivery.point_bound P v (a₁.mono (closedBall_subset_closedBall (min_le_left _ _)))
    ((X i).integrable.mono_set i₀) ?_ Z
  refine le_trans (count (critical_bound s.exceptional_mem.1 0) (X i) m₀
    measurableSet_closedBall j₀ i₀ (n:=n) ?_)
    (mul_le_mul_of_nonneg_left (add_le_add U x) (Nat.cast_nonneg _))
  rintro ⟨w,t,e,f₀,g,h⟩
  exact f ⟨w,t,e,f₀,fun l d ↦ closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (min_le_right _ _) P.le) (g l d),h⟩

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
