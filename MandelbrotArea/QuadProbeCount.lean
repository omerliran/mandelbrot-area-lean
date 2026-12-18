module

public import MandelbrotArea.QuadProbeDominance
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
# The transfer test needs at most linearly many annuli at inverse precision X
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
namespace Count
variable {α : ℝ}

public lemma annuli (k : 1 ≤ K) (p : 0 < T) (a : 0 < α) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ X : ℝ, 1 ≤ X → ∃ m : ℕ, (m:ℝ) ≤ S*X ∧
    16*K*(2*(Cutoff.allowance K + T/(α/X))) < (m:ℝ)*(7*π/1024) := by
  let D := 16*K*(2*(Cutoff.allowance K+T/α)) / (7*π/1024)
  have u := one_pos.trans_le k
  have v : 0 ≤ Cutoff.allowance K := by unfold Cutoff.allowance; positivity
  have j : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,by linarith only [j],?_⟩
  intro X x
  have w := one_pos.trans_le x
  refine ⟨⌊D*X⌋₊+1,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [x,Nat.floor_le (mul_nonneg j w.le)]
  rw [Nat.cast_add,Nat.cast_one,div_div_eq_mul_div,← div_mul_eq_mul_div]
  have b := Nat.lt_floor_add_one (D*X)
  conv_lhs at b => unfold D; rw [div_mul_eq_mul_div]
  rw [div_lt_iff₀ (by positivity)] at b
  linarith only [b, mul_le_mul_of_nonneg_left x
    (show 0 ≤ K*Cutoff.allowance K by positivity)]

public lemma exponential {S : ℝ} (p : 0 ≤ A) (q : 0 ≤ B) (x : 1 ≤ X)
    (h : (m:ℝ) ≤ S*X) : A*B^m ≤ Real.exp ((A+B*S)*X) := by
  have u : A ≤ Real.exp (A*X) := by
    linarith only [Real.add_one_le_exp (A*X),le_mul_of_one_le_right p x]
  have v : B ≤ Real.exp B := by linarith only [Real.add_one_le_exp B]
  apply (mul_le_mul u (pow_le_pow_left₀ q v m) (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h q]

public lemma costs (k : 1 ≤ K) {S : ℝ} (s : 1 ≤ S) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {X : ℝ} {m : ℕ}, 1 ≤ X → (m:ℝ) ≤ S*X →
      6000*annulusRange K m ≤ Real.exp (P*X) ∧
      annulusCost K m*353*K ≤ Real.exp (P*X) := by
  let A := 6000*(K+4*K*(131072*K))
  let B := 65536*(K*(131072*K))^3*353*K
  have t := one_pos.trans_le k
  have a : 0 ≤ A := by unfold A; positivity
  have b : 0 ≤ B := by unfold B; positivity
  refine ⟨max (A+8*S) (B+8^3*S),le_max_of_le_left (by linarith only [s,a]),?_⟩
  intro X m x l
  have u := (one_pos.trans_le x).le
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) u))
    apply le_trans _ (exponential a (by norm_num : (0:ℝ) ≤ 8) x l)
    unfold A annulusRange
    linarith only [le_mul_of_one_le_right t.le (one_le_pow₀ (n:=m) (by norm_num : (1:ℝ) ≤ 8))]
  apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) u))
  apply le_trans _ (exponential b (by norm_num : (0:ℝ) ≤ 8^3) x l)
  unfold B annulusCost
  rw [← pow_mul, Nat.mul_comm 3 m, pow_mul]
  exact le_of_eq (by ring)

end Count

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
