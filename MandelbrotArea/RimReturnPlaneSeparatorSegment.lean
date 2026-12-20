module

public import MandelbrotArea.RimReturnPlaneSeparatorTarget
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
# Normalized phase segments and the cost of landing at zero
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


/-- A return segment in phase coordinates translated by a moving
base point. Only the source is translated. -/
@[expose] public def segment (c : ℂ) (κ ν : ι → ℕ) (Z : ι → ℂ) (i : ι) (z : ℂ) :=
  returns c κ ν i (Z i + z)

public lemma entire (c : ℂ) (κ ν : ι → ℕ) (Z : ι → ℂ) (i : ι) :
    AnalyticOnNhd ℂ (segment c κ ν Z i) univ := by
  intro z _
  exact (returns_entire c κ ν i _ (mem_univ _)).fun_comp
    (f:=fun w ↦ Z i + w) (analyticAt_const.add analyticAt_id)

public lemma slope (c : ℂ) (κ ν : ι → ℕ) (Z : ι → ℂ) (i : ι) (z : ℂ) :
    deriv (segment c κ ν Z i) z = deriv (returns c κ ν i) (Z i + z) := by
  have d := (returns_entire c κ ν i _ (mem_univ (Z i + z))).differentiableAt
  change deriv (returns c κ ν i ∘ (Z i + ·)) z = _
  simpa only [mul_one] using
    (d.hasDerivAt.comp z ((hasDerivAt_id' z).const_add (Z i))).deriv

public lemma slope_at (s : InfiniteReturns c) (κ ν : ι → ℕ) (Z : ι → ℂ)
    (i : ι) (z : ℂ) :
    deriv (segment c κ ν Z i) z =
      deriv ((quad c)^[ν i+1]) (critical (κ i) c*(Z i + z)) := by
  rw [slope,returns_deriv s,(state _ _ _).2.deriv]
  rfl

public lemma to_zero (s : InfiniteReturns c) (κ ν : ι → ℕ) (Z : ι → ℂ) (i : ι)
    (q : 0 < K) (p : 0 < d)
    (h : K/d < ‖deriv (segment c κ ν Z i) z‖)
    (v : ‖deriv (segment c κ ν Z i) z‖ ≤ C)
    (f : Landing c (critical (κ i) c) (ν i+1) (segment c κ ν Z i z) K) :
    ∃ w, segment c κ ν Z i w = 0 ∧ dist w z < d ∧
      ‖deriv (segment c κ ν Z i) w‖ ≤ K*C := by
  let u := critical (κ i) c
  have a : u ≠ 0 := s.no_center _
  have j := norm_pos_iff.mpr a
  obtain ⟨w,W,E,F⟩ := f (u*(Z i+z)) (by
    rw [segment,returns,mul_div_cancel₀ _ a])
  rw [slope_at s] at h v
  have b : u*(Z i+(w/u-Z i)) = w := by rw [add_sub_cancel,mul_div_cancel₀ _ a]
  refine ⟨w/u-Z i,?_,?_,?_⟩
  · rw [segment,returns,b,W,zero_div]
  · have t : dist w (u*(Z i+z)) < d*‖u‖ := by
      apply lt_of_mul_lt_mul_right _ (norm_nonneg (deriv ((quad c)^[ν i+1]) (u*(Z i+z))))
      apply E.trans_lt
      have V := (div_lt_iff₀ p).mp h
      linarith only [mul_lt_mul_of_pos_right V j]
    rw [dist_eq_norm,← sub_add_eq_sub_sub]
    simpa only [dist_eq_norm,mul_div_cancel_left₀ _ a] using
      (Plane.scale_dist (x:=w) (y:=u*(Z i+z)) u).trans_lt ((div_lt_iff₀ j).mpr t)
  · rw [slope_at s,b]
    exact F.trans (mul_le_mul_of_nonneg_left v q.le)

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
