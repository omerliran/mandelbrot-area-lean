module

public import MandelbrotArea.QuadHighSmall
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
# Polynomially deep visits suffice without estimates of earlier derivatives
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
open Punctures Prefix Flight.Jet
namespace High
variable {α η ρ : ℝ}
public lemma majorize (s : c ∉ attracting) (d : Contacts.Deep c n T) (p : 0 < T) (N : ℕ) :
    T^N * energy c n N ≤ weights c n := by
  unfold energy weights
  rw [Finset.mul_sum,Finset.sum_range_succ']
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply Finset.sum_le_sum
  intro i b
  have l := Finset.mem_range.mp b
  have u := norm_pos_iff.mpr (regular_point (no_short_of_out s (n+1)).nonzero l.le)
  have z : T*(‖critical n c‖/‖critical i c‖) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ u,one_mul]
    exact d i l
  rw [atom,← mul_div_assoc,← mul_pow,← one_div]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by positivity) z) (by positivity)

public theorem power (s : c ∉ attracting) (a : 1 ≤ A) (N : ℕ)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧
      ∃ T : ℝ, 0 < T ∧ Contacts.Deep c n T ∧ (n:ℝ)+1 ≤ T^N) :
    Ample c := by
  apply vanishing s a (N*4+N)
  intro δ v
  have b : ∀ᶠ n : ℕ in atTop, 1/δ ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  apply (h.and_eventually b).mono
  rintro n ⟨⟨e,T,p,d,y⟩,z⟩
  refine ⟨e,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos p (N*4+N))
  apply (majorize s d p _).trans
  apply (no_short_of_out s n).mass.trans
  apply (pow_le_pow_left₀ (by positivity) y 4).trans
  rw [pow_add,pow_mul,mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  exact (div_le_iff₀ v).mp (by linarith only [z,y])

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
