module

public import MandelbrotArea.RimReturnPlaneDuoShadow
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
# The order test is dynamically obstructed by a common lag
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

public lemma Pair.distance (s : InfiniteReturns c) (h : Pair c k i j T σ ε)
    (p : 0 ≤ ε) : dist (Moment.point c k i) (Moment.point c k j) ≤ ε*T := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h.left p)
  rw [Moment.point,Moment.point,scale_dist,norm_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [dist_eq_norm]
  exact (div_le_iff₀ (norm_pos_iff.mpr (s.no_center i))).mp h.small

/-- A necessary correction to the successive-collision test. Shielding itself
excludes those time-disjoint pairs. Even overlapping isolated pairs must repeat
with the same lag. No geometric test and no failure of coverage are used. -/
public theorem common_lag (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℂ} {k i j n m : ℕ}, InfiniteReturns c →
      Shielded c k B → Pair c k i j T σ ε → Pair c k n m T σ ε →
      j ≤ m → n < j ∧ j-i = m-n := by
  obtain ⟨A,y,W⟩ := FlightWindow.source b
  obtain ⟨η,g,H⟩ := floors b t p
  obtain ⟨γ,q,F⟩ := follows t y g (half_pos p)
  have u := one_pos.trans_le t
  refine ⟨γ/T,by positivity,?_⟩
  intro c k i j n m s h X Y l
  have Ω := W s h (norm_nonneg _)
  have E := (H s h X.first X.last X.separate X.left X.right X.close).2
  have D := X.distance s (by positivity)
  rw [div_mul_cancel₀ _ u.ne'] at D
  have I := X.first
  have J := Y.first
  constructor
  · by_contra! e
    have C := F Ω e (J.le.trans Y.last) E X.right Y.left D
    exact (C.trans (half_lt_self p)).not_ge (Y.separate.2 _ (by omega) (by omega))
  have C := F Ω l Y.last E X.right Y.right D
  have P : m-j+i = n := by
    by_contra f
    have Z := Y.separate.2 _ (show m-j+i < m by omega) f
    linarith only [Z,C,Y.close,dist_triangle_right
      (Moment.point c k (m-j+i)) (Moment.point c k n) (Moment.point c k m)]
  omega

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
