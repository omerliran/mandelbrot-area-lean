module

public import MandelbrotArea.RimReturnPlaneLinearRepeat
public import MandelbrotArea.RimReturnPlaneLinearBlock
public import MandelbrotArea.RimReturnPlaneMotionRatio
public import MandelbrotArea.RescaleGrowingSpan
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

/-!
# All bounded critical ratios stay close well inside the center disk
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

/-- A bound common to all ratios with bounded numerator at the
base parameter. The denominator may correspond to any time. -/
public theorem ratios (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k i j : ℕ}, Shielded c k B → i ≤ k → j ≤ k →
      ‖critical j c‖ ≤ T*‖critical k c‖ → ∀ a ∈ ball c (proximity c k/2),
        ‖critical j a/critical i a‖ ≤ C := by
  refine ⟨max 1 (ratioBound 3 (T^2*B)*Rescaling.Span.thickness 3+1),le_max_left ..,?_⟩
  intro k i j U I J P a D
  have q := proximity_pos s.exceptional_mem.2 k
  have V : ‖Moment.point c k j‖ ≤ T := by
    rwa [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))]
  refine le_trans ?_ (le_max_right ..)
  apply ratio_bound s b t U I J V q (gap_clear c k)
    (show 0 < proximity c k/4 by positivity)
    (show 3*(proximity c k/4)+proximity c k/4 ≤ proximity c k by linarith only)
    (by norm_num : (1:ℝ) ≤ 3) le_rfl
  linarith only [mem_ball.mp D]

/-- A small displacement relative to the nearest center keeps
these ratios close, with an absolute error. -/
public theorem quiet (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ {k i j : ℕ}, Shielded c k B → i ≤ k → j ≤ k →
      ‖critical j c‖ ≤ T*‖critical k c‖ → ∀ a, dist a c ≤ δ*proximity c k →
        ‖critical j a/critical i a-critical j c/critical i c‖ ≤ ε := by
  obtain ⟨C,u,F⟩ := ratios s b t
  have v := one_pos.trans_le u
  let δ := min (1/4) (ε/(4*C))
  refine ⟨δ,by unfold δ;positivity,(min_le_left ..).trans_lt (by norm_num),?_⟩
  intro k i j U I J P a D
  have q := proximity_pos s.exceptional_mem.2 k
  let G := fun x ↦ critical j x/critical i x
  have A : AnalyticOnNhd ℂ G (ball c (proximity c k/2)) :=
    (ratio_analytic (gap_clear c k) I j).mono (ball_subset_ball (half_le_self q.le))
  have H : MapsTo G (ball c (proximity c k/2)) (closedBall (G c) (2*C)) := by
    intro x X
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact norm_sub_le_of_le (F U I J P x X) (F U I J P c (mem_ball_self (half_pos q)))
  have W : a ∈ ball c (proximity c k/2) := by
    rw [mem_ball]
    linarith only [D,q,mul_le_mul_of_nonneg_right (show δ ≤ 1/4 from min_le_left ..) q.le]
  have L := Complex.dist_le_div_mul_dist_of_mapsTo_ball A.differentiableOn H W
  rw [dist_eq_norm (G a) (G c)] at L
  refine L.trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (half_pos q)]
  have S := (le_div_iff₀ (by positivity : 0 < 4*C)).mp
    (show δ ≤ ε/(4*C) from min_le_right ..)
  linarith only [mul_le_mul_of_nonneg_right S q.le,mul_le_mul_of_nonneg_left D v.le]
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
