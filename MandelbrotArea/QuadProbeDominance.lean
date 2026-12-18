module

public import MandelbrotArea.QuadProbeComparison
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
# Relative transversality for finite transfer tests
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures

public theorem dominates_at (k : 1 ≤ K) (a : 0 < A) (t : 0 < T) (e : 0 < ε)
    (f : 16*K*(2*(Cutoff.allowance K + T/ε)) < (m:ℝ)*(7*π/1024)) :
    ∃ R C : ℝ, K ≤ R ∧ 0 < C ∧ R = annulusRange K m ∧ C = annulusCost K m*353*K ∧
    ∀ {c M : ℂ} {n : ℕ} {D : ℝ} {b : ℕ → ℂ},
      ‖c‖ ≤ 2 → 0 < n → Chain c n b → Scale c n ‖critical n c‖ K →
      Contacts.Deep c n (6000*R) → C * Weight.energy c n ≤ 1 →
      2*K*A ≤ ε*D → Partner c n M R A (T*D) →
      ‖M‖ ≤ ε*D*‖mass b n‖ := by
  have k₀ := one_pos.trans_le k
  obtain ⟨R,C,y,h,i,j,s⟩ := compare_at k (show 0 ≤ T/ε by positivity) f
  refine ⟨R,C,y,h,i,j,?_⟩
  intro c M n D b c₀ n₀ g p v u z q
  by_contra! j
  have d := pos_of_mul_pos_right ((show 0 < 2*K*A by positivity).trans_le z) e.le
  have m := lt_of_le_of_lt (by positivity) j
  let w := mass b n / M
  refine s (x:=w) c₀ n₀ g p v u q ?_ ?_ (div_mul_cancel₀ _ (norm_pos_iff.mp m)).symm
  · unfold w
    rw [norm_div,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ m]
    linarith only [j,mul_le_mul_of_nonneg_right z (norm_nonneg (mass b n))]
  · unfold w
    rw [norm_div,div_mul_eq_mul_div,div_le_div_iff₀ m e]
    linarith only [mul_lt_mul_of_pos_left j t]

public theorem dominates (k : 1 ≤ K) (a : 0 < A) (t : 0 < T) (e : 0 < ε) :
    ∃ R C : ℝ, K ≤ R ∧ 0 < C ∧
    ∀ {c M : ℂ} {n : ℕ} {D : ℝ} {b : ℕ → ℂ},
      ‖c‖ ≤ 2 → 0 < n → Chain c n b → Scale c n ‖critical n c‖ K →
      Contacts.Deep c n (6000*R) → C * Weight.energy c n ≤ 1 →
      2*K*A ≤ ε*D → Partner c n M R A (T*D) →
      ‖M‖ ≤ ε*D*‖mass b n‖ := by
  obtain ⟨m,f⟩ := exists_nat_gt (16*K*(2*(Cutoff.allowance K + T/ε)) / (7*π/1024))
  rw [div_lt_iff₀ (by positivity)] at f
  obtain ⟨R,D,j,y,_,_,b⟩ := dominates_at k a t e f
  exact ⟨R,D,j,y,b⟩

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
