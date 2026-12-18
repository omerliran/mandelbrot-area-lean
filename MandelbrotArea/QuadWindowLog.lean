module

public import MandelbrotArea.QuadWindowSource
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
# Uniformly short steps between two nonzero levels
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
namespace Window
variable {H H' : ↑components}
public lemma gap_log (p : 0 < d) (v : d ≤ ‖x‖) (h : ‖x‖ ≤ ‖y‖) (q : ‖y‖ ≤ R) :
    0 ≤ (Complex.log (y/x)).re ∧ ‖Complex.log (y/x)‖ ≤ R/d + 4 := by
  have b := p.trans_le v
  have t : 1 ≤ ‖y/x‖ := by rw [norm_div]; exact (one_le_div b).mpr h
  have g := Real.log_nonneg t
  have f : ‖y/x‖ ≤ R/d := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right q b.le).trans
      (div_le_div_of_nonneg_left ((norm_nonneg _).trans q) p v)
  rw [Complex.log_re]
  refine ⟨g,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [Complex.log_re,abs_of_nonneg g,Complex.log_im]
  linarith only [f,Real.log_le_sub_one_of_pos (one_pos.trans_le t),
    Complex.abs_arg_le_pi (y/x),Real.pi_lt_four]

public lemma root (p : 0 < d) (v : d ≤ ‖x‖) (h : ‖x‖ ≤ ‖y‖) (q : ‖y‖ ≤ R)
    (m : 0 < N) (l : 8*(R/d+4) ≤ N) :
    ∃ a : ℂ, 1 ≤ ‖a‖ ∧ ‖a-1‖ < 1/2 ∧ x*a^N = y := by
  have b := p.trans_le v
  have u := b.trans_le h
  have t : 0 < (N:ℝ) := by exact_mod_cast m
  have w : (N:ℂ) ≠ 0 := by exact_mod_cast m.ne'
  obtain ⟨r,e⟩ := gap_log p v h q
  let z := Complex.log (y/x)/(N:ℂ)
  have j : 0 ≤ z.re := by
    unfold z
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
    exact div_nonneg r t.le
  have k : ‖z‖ ≤ 1/8 := by
    unfold z
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ t]
    linarith only [e,l]
  refine ⟨Complex.exp z,by rw [Complex.norm_exp]; exact Real.one_le_exp_iff.mpr j,?_,?_⟩
  · linarith only [k,Complex.norm_exp_sub_one_le (show ‖z‖ ≤ 1 by linarith)]
  · unfold z
    rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ w,
      Complex.exp_log (div_ne_zero (norm_pos_iff.mp u) (norm_pos_iff.mp b)),
      mul_div_cancel₀ _ (norm_pos_iff.mp b)]

public lemma steps (p : 0 < d) (v : d ≤ ‖x‖) (h : ‖x‖ ≤ ‖y‖) (q : ‖y‖ ≤ R)
    (m : 0 < N) (l : 8*(R/d+4) ≤ N) :
    ∃ b : ℕ → ℂ, b 0 = x ∧ b N = y ∧
      (∀ i ≤ N, ‖x‖ ≤ ‖b i‖ ∧ ‖b i‖ ≤ ‖y‖) ∧
      ∀ i < N, dist (b (i+1)) (b i) < ‖b i‖/2 := by
  obtain ⟨a,r,s,t⟩ := root p v h q m l
  refine ⟨fun i ↦ x*a^i,by simp,t,?_,?_⟩
  · intro i k
    rw [← t,norm_mul,norm_pow,norm_mul,norm_pow]
    exact ⟨le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r k) (norm_nonneg _)⟩
  intro i _
  dsimp only
  rw [dist_eq_norm,pow_succ,← mul_assoc,← mul_sub_one,norm_mul]
  have u : 0 < ‖x*a^i‖ := by
    rw [norm_mul,norm_pow]
    exact mul_pos (p.trans_le v) (pow_pos (one_pos.trans_le r) _)
  linarith only [mul_lt_mul_of_pos_left s u]

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
