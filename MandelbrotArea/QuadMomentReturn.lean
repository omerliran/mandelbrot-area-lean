module

public import MandelbrotArea.QuadMomentSaving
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
# Depth is automatic under a power saving at a bounded derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Moment
variable {β γ L Y : ℝ} {k : ℕ}
public lemma time_large (p : 0 < δ) : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)^δ) atTop atTop := by
  have a : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atTop p).comp a

public lemma automatic (p : 0 < δ) (v : 0 < A) (B : ℝ) (l : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℂ, c ∉ attracting →
      ‖dyn c (n+1)‖ ≤ A → ((n:ℝ)+1)^δ*Weight.energy c n ≤ B →
      Contacts.Deep c n L := by
  filter_upwards [(time_large p).eventually (eventually_gt_atTop (8*(L+2)^3*A*B))]
    with n t c s h m
  apply deep s l
  have w := Weight.nonnegative c n
  have a := mul_le_mul_of_nonneg_left m (show 0 ≤ 8*(L+2)^3*A by positivity)
  have b : 0 < ((n:ℝ)+1)^δ := by positivity
  apply lt_of_mul_lt_mul_left _ b.le
  linarith only [a,t,mul_le_mul_of_nonneg_right h
    (show 0 ≤ ((n:ℝ)+1)^δ*8*(L+2)^3*Weight.energy c n by positivity)]

open Contacts

public theorem gain_test (p : 0 < δ) (v : 1 ≤ A) (y : 0 < B) (l : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℂ, c ∉ attracting →
      ‖dyn c (n+1)‖ ≤ A → ((n:ℝ)+1)^δ*Weight.energy c n ≤ B →
      T < gain c n ∧ period (closest c n) = n+1 ∧
      proximity c n*jac (closest c n) ≤ 2*‖dyn c (n+1)‖ ∧
      ∃ r : ℝ, Shape.Window (closest c n) r ∧ T ≤ r*jac (closest c n) := by
  have g := range p (by norm_num : (0:ℝ) < 4)
  obtain ⟨L,b,t⟩ := Window.isolate v (show 0 < B+1 by positivity) g.1 g.2 l
  filter_upwards [automatic p (one_pos.trans_le v) B (show 0 < L by linarith only [b]),
    eventually_gt_atTop 0] with n e a c s h m
  exact t s a h (e c s h m) (from_time s p m)

/-- A power saving of any fixed order wins. The only other numerical
hypothesis is a bound for the terminal spatial derivative. -/
public theorem coverage (s : c ∉ attracting) (p : 0 < δ) (v : 1 ≤ A) (y : 0 < B)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ ((n:ℝ)+1)^δ*Weight.energy c n ≤ B) :
    Ample c := by
  have g := range p (by norm_num : (0:ℝ) < 4)
  apply Lift.coverage s v (show 0 < B+1 by positivity) g.1 g.2
  intro L b
  have t := automatic p (one_pos.trans_le v) B (show 0 < L by linarith only [b])
  exact (h.and_eventually t).mono fun _ k ↦ ⟨k.1.1,k.2 c s k.1.1 k.1.2,from_time s p k.1.2⟩

public theorem obstruction (s : c ∉ attracting) (f : ¬Ample c)
    (p : 0 < δ) (v : 1 ≤ A) (B : ℝ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → B < ((n:ℝ)+1)^δ*Weight.energy c n := by
  by_contra h
  have u := not_eventually.mp h
  apply f (coverage s p v (one_pos.trans_le (le_max_left 1 B)) _)
  refine u.mono ?_
  intro n t
  obtain ⟨a,b⟩ := not_imp.mp t
  exact ⟨a,(le_of_not_gt b).trans (le_max_right _ _)⟩

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
