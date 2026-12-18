module

public import MandelbrotArea.QuadBandPair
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
# A uniform cost for each pair of scales with a nearly constant even part
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

public lemma regular_loss (p : 0 < t) (a : ℂ)
    (d : AnalyticOnNhd ℂ H (closedBall 0 (4*t))) :
    IntegrableOn (Cutoff.loss (dilate (normal a H) t)) band := by
  have y : ContinuousOn (dilate (normal a H) t) closedBand := by
    have j : MapsTo (fun z : ℂ ↦ (t:ℂ)*z) closedBand (closedBall 0 (4*t)) := by
      intro z hz
      rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,mul_comm]
      exact mul_le_mul_of_nonneg_right hz.2 p.le
    have e (z : ℂ) (m : z ∈ closedBand) : (t:ℂ)*z ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr p.ne')
        (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) m.1))
    unfold dilate normal
    exact ((continuousOn_const.div (by fun_prop) (fun z m ↦ pow_ne_zero _ (e z m))).add
      (continuousOn_const.div (by fun_prop) e)).add (d.continuousOn.comp (by fun_prop) j)
  have v : MapsTo Neg.neg closedBand closedBand := fun z m ↦ by
    change ‖-z‖ ∈ Icc (3:ℝ) 4
    rw [norm_neg]
    exact m
  have u := y.comp continuous_neg.continuousOn v
  have b : ContinuousOn (Cutoff.loss (dilate (normal a H) t)) closedBand :=
    (y.norm.add u.norm).sub (y.add u).norm
  exact (b.integrableOn_compact closedBand_compact).mono_set band_closure

public lemma even_estimate (p : 0 < t) (e : 4096*‖a‖ ≤ t) (m : z ∈ band)
    (k : t ≤ R) (v : R ≤ 2*t)
    (q : ∀ w ∈ closedBall (0:ℂ) (8*t), ‖symmetric H w - 1‖ ≤ 1/(2048*t)) :
    ‖symmetric (dilate (normal a H) R) z - 1‖ ≤ 1/(1024*t) := by
  have b := p.trans_le k
  have y : ‖(R:ℂ)*z‖ = R*‖z‖ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg b.le]
  have h : (R:ℂ)*z ∈ closedBall (0:ℂ) (8*t) := by
    rw [mem_closedBall_zero_iff,y]
    exact (mul_le_mul v (band_closure m).2 (norm_nonneg _) (by positivity)).trans (by linarith)
  have l : t ≤ ‖(R:ℂ)*z‖ := by
    rw [y]
    exact k.trans (le_mul_of_one_le_right b.le
      ((by norm_num : (1:ℝ) ≤ 3).trans (band_closure m).1))
  have w : symmetric (dilate (normal a H) R) z - 1 =
      2*a/((R:ℂ)*z)^2 + (symmetric H ((R:ℂ)*z)-1) := by
    simp only [symmetric,dilate,normal,mul_neg,neg_sq,div_neg]
    ring
  have o := p.trans_le l
  have u : ‖2*a/((R:ℂ)*z)^2‖ ≤ 1/(2048*t) := by
    rw [norm_div,norm_mul,Complex.norm_two,norm_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right e p.le,pow_le_pow_left₀ p.le l 2]
  rw [w]
  exact (norm_add_le _ _).trans ((add_le_add u (q _ h)).trans (le_of_eq (by ring)))

public theorem lower (p : 1 ≤ t) (e : 4096*‖a‖ ≤ t)
    (d : AnalyticOnNhd ℂ H (closedBall 0 (8*t)))
    (q : ∀ w ∈ closedBall (0:ℂ) (8*t), ‖symmetric H w - 1‖ ≤ 1/(2048*t)) :
    7*π/1024 ≤ t^2 * ((∫ z in band, Cutoff.loss (dilate (normal a H) t) z) +
      ∫ z in band, Cutoff.loss (dilate (normal a H) (2*t)) z) := by
  have b := one_pos.trans_le p
  obtain ⟨m,y,w⟩ := difference_data b d
  have u := regular_loss b a (d.mono (closedBall_subset_closedBall (by linarith : 4*t ≤ 8*t)))
  have v := regular_loss (by positivity : 0 < 2*t) a
    (d.mono (closedBall_subset_closedBall (by linarith : 4*(2*t) ≤ 8*t)))
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat] at v
  have l := signal (by positivity : 0 < 1/(1024*t))
    (by rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith) u v m y w
    (fun _ e₀ ↦ even_estimate b e e₀ le_rfl (by linarith) q)
    (fun _ e₀ ↦ by
      simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
        even_estimate b e e₀ (by linarith : t ≤ 2*t) le_rfl q)
    (fun _ e₀ ↦ difference_eq b _ _ e₀)
  exact le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_left l (sq_nonneg t))

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
