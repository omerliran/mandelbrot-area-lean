module

public import MandelbrotArea.RimReturnPlaneAllowanceReference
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# A lower bound for the sum of the first parameter velocities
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

/-- Either the linear response is large in total or the second
moment detects a failure of the linear approximation. -/
public theorem necessary_motion (b : 1 ≤ B) :
    ∃ η > (0:ℝ), ∀ {c : ℂ} {k n : ℕ},
      InfiniteReturns c → Shielded c k B → n ≤ k →
      η < proximity c n * speeds c n ∨
      η^2 * ‖critical k c‖^2 < (proximity c n)^2 * moment c n := by
  obtain ⟨η,p,H⟩ := velocity_test b
  refine ⟨η,p,?_⟩
  intro c k n s U I
  have t := proximity_pos s.exceptional_mem.2 n
  have g := norm_pos_iff.mpr (s.no_center k)
  by_contra! A
  have Y := H s U I (K:=η*‖critical k c‖^2/proximity c n) (by positivity)
    (by
      rw [le_div_iff₀ t]
      linarith only [mul_le_mul_of_nonneg_left A.1 (sq_nonneg ‖critical k c‖)])
    (by
      rw [div_pow,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left A.2 (sq_nonneg ‖critical k c‖)])
  rw [div_mul_cancel₀ _ t.ne'] at Y
  exact Y.false

public lemma bound_moment (p : 0 ≤ K)
    (v : ∀ i < n, ‖partialSum c (i+1)‖ ≤ K) : moment c n ≤ K*speeds c n := by
  unfold moment speeds
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      (f:=fun i ↦ ‖velocity c i‖) (fun _ _ _ ↦ norm_nonneg _)) p)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i y ↦
    mul_le_mul_of_nonneg_right (v i (Finset.mem_range.mp y)) (norm_nonneg _)

/-- No smallness or gain condition on d_n is needed. Only sums
strictly before the terminal index enter the correction. -/
public theorem linear_floor (b : 1 ≤ B) :
    ∃ γ > (0:ℝ), ∀ {c : ℂ} {k n : ℕ} {K : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → 0 ≤ K →
      (∀ i < n, ‖partialSum c (i+1)‖ ≤ K) →
      γ*‖critical k c‖^2 < proximity c n * speeds c n *
        (‖critical k c‖^2 + proximity c n * K) := by
  obtain ⟨η,p,H⟩ := necessary_motion b
  refine ⟨min η (η^2),by positivity,?_⟩
  intro c k n K s U I a v
  have t := proximity_pos s.exceptional_mem.2 n
  have g := norm_pos_iff.mpr (s.no_center k)
  have w : 0 ≤ speeds c n := by unfold speeds; positivity
  rcases H s U I with Y|Y
  · linarith only [mul_lt_mul_of_pos_right ((min_le_left η (η^2)).trans_lt Y)
      (show 0 < ‖critical k c‖^2 by positivity),
      show 0 ≤ proximity c n ^2*speeds c n*K by positivity]
  linarith only [Y,mul_le_mul_of_nonneg_left (bound_moment a v) (sq_nonneg (proximity c n)),
    mul_le_mul_of_nonneg_right (min_le_right η (η^2)) (sq_nonneg ‖critical k c‖),
    show 0 ≤ proximity c n*speeds c n*‖critical k c‖^2 by positivity]
end Allowance
end Intervals
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
