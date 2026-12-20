module

public import MandelbrotArea.RimReturnPlaneLagParabolic
public import MandelbrotArea.RimReturnPlaneMotionRun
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
# The scale of a close collision is automatically small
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

/-- Shielded scales shrink with time at an infinitely returning
parameter. The escaping point can be chosen before the time. -/
public theorem shrink (s : InfiniteReturns c) (b : 1 ≤ B) (e : 0 < ε) :
    ∀ᶠ k in atTop, Shielded c k B → ‖critical k c‖ < ε := by
  obtain ⟨α,p,_,H⟩ := Extension.base b
  obtain ⟨z,m,U⟩ := Recurrence.escape_near (value_boundary s)
    (show 0 < (α*ε)^2/4/16 by positivity)
  have D : ∃ n, 3 < ‖(quad c)^[n] z‖ := by
    by_contra! V
    exact U (Tip.bounded_of s.exceptional_mem.1 (B:=3) V)
  obtain ⟨n,P⟩ := D
  filter_upwards [eventually_ge_atTop n] with k l v
  by_contra! R
  have J := (H s.exceptional_mem.2 v).clear.orbit l
    (closedBall_subset_closedBall (show (α*ε)^2/4/16 ≤ (α*‖critical k c‖)^2/4/16 by
      gcongr) (ball_subset_closedBall m))
  rw [dist_eq_norm] at J
  linarith only [J,P,critical_bound s.exceptional_mem.1 n,
    norm_sub_norm_le ((quad c)^[n] z) (critical n c)]

/-- Close pairs alone force small scale. -/
public lemma automatic (s : InfiniteReturns c) (b : 1 ≤ B) (T η : ℝ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B →
      Revisit c k i j T η δ → ‖critical k c‖ < ε := by
  by_contra! P
  let a := fun n : ℕ ↦ (1:ℝ)/(n+1:ℝ)
  choose k i j U V H using fun n ↦ P (a n) (by unfold a; positivity)
  have q : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have z := Revisit.late_levels (κ₀:=k) (I₀:=i) (J₁:=j) (T:=T) (η:=η) s b
    (fun _ p ↦ (q.eventually (ge_mem_nhds p)).mono fun n w ↦ ⟨U n,(V n).relax w⟩)
  obtain ⟨n,l⟩ := (z.eventually (shrink s b e)).exists
  exact (H n).not_gt (l (U n))

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
