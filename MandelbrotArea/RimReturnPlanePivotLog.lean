module

public import MandelbrotArea.RimReturnPlanePivotRatio
public import MandelbrotArea.CubicChange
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
# All logarithmic velocities compared to any bounded reference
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
namespace Pivot
open Revisit

/-- Logarithmic derivative of a critical ratio. -/
public lemma ratio_log (s : InfiniteReturns c) (i m : ℕ) :
    deriv (fun a ↦ critical i a/critical m a) c / (critical i c/critical m c) =
      velocity c i-velocity c m := by
  have h := s.no_center m
  have q := s.no_center i
  rw [((critical_entire i c).hasDerivAt.fun_div
    (critical_entire m c).hasDerivAt h).deriv,velocity,velocity]
  field_simp

/-- A shield and any reference point within a bounded band suffice.
There is no hypothesis on the derivative of either visit. -/
public theorem log_gap (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k m : ℕ}, Shielded c k B → m ≤ k →
      ‖critical k c‖ ≤ ‖critical m c‖ → ‖critical m c‖ ≤ T*‖critical k c‖ →
      ∀ i ≤ k, ∀ M : ℝ, 1 ≤ M → ‖critical i c‖ ≤ M*‖critical k c‖ →
        proximity c k * ‖velocity c i-velocity c m‖ ≤ 4*Real.log (C*M) := by
  obtain ⟨D,u,F⟩ := ratios s b t
  have a := one_pos.trans_le u
  let C := D+1
  have v : 1 ≤ C := by unfold C;linarith only [u]
  refine ⟨C,v,?_⟩
  intro k m U l G H i I M h Z
  let g := fun x ↦ critical i x/critical m x
  have w := proximity_pos s.exceptional_mem.2 k
  have P := half_pos w
  have E : AnalyticOnNhd ℂ g (ball c (proximity c k/2)) :=
    (ratio_analytic (gap_clear c k) l i).mono (ball_subset_ball (half_le_self w.le))
  have V (x) (X : x ∈ ball c (proximity c k/2)) : 1 < C*‖g x‖ := by
    have Y := gap_clear c k x (ball_subset_ball (half_le_self w.le) X)
    have A := norm_pos_iff.mpr (Y i (Nat.lt_succ_of_le I))
    have B₀ := norm_pos_iff.mpr (Y m (Nat.lt_succ_of_le l))
    have Q := F U I l H x X
    rw [norm_div,div_le_iff₀ A] at Q
    unfold g
    rw [norm_div,← mul_div_assoc,one_lt_div B₀]
    unfold C
    linarith only [Q,A]
  have J := V c (mem_ball_self P)
  have Q := logarithmic_change P (one_pos.trans_le v) E (fun x X ↦ (V x X).le) J
  have Y : 0 < ‖g c‖ := pos_of_mul_pos_right (one_pos.trans J) (zero_le_one.trans v)
  have R : ‖g c‖ ≤ M := by
    unfold g
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center m))]
    exact Z.trans (mul_le_mul_of_nonneg_left G (zero_le_one.trans h))
  have K := Real.log_le_log (one_pos.trans J)
    (mul_le_mul_of_nonneg_left R (zero_le_one.trans v))
  rw [← ratio_log s i m]
  change proximity c k * ‖deriv g c/g c‖ ≤ _
  rw [norm_div,← mul_div_assoc,div_le_iff₀ Y]
  linarith only [Q,mul_le_mul_of_nonneg_right K Y.le]
end Pivot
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
