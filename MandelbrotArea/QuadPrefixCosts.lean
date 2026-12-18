module

public import MandelbrotArea.QuadPrefixRing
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
# Initial and outer contributions of a stopped chain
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
namespace Prefix
open Punctures
variable (h : Tube c n r R B) (l : i ≤ n)
include h l

public lemma initial_estimate (a : r ≤ t) :
    (∫ z in ball 0 t, ‖2/z^2 - start c i r z‖) ≤
      24*π + 4*π*Real.log (t/r) := by
  have p := h.pos
  have g := h.initial_integrable_to l t
  have e : (∫ z in ball 0 r, ‖2/z^2 - start c i r z‖) ≤ 24*π := by
    have b : (∫ z in ball 0 r, ‖2/z^2 - start c i r z‖) ≤
        ∫ _ : ℂ in ball 0 r, 24/r^2 :=
      setIntegral_mono_on (h.initial_integrable_to l r).norm
        (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun z _ ↦ h.initial_bound_to l z
    rw [setIntegral_const,Univalent.Cut.ball_area _ p.le,smul_eq_mul] at b
    exact b.trans (le_of_eq (by field_simp))
  have q : (∫ z in ball 0 t \ ball 0 r, ‖2/z^2 - start c i r z‖) ≤
      ∫ z : ℂ in ball 0 t \ ball 0 r, 2*(‖z‖^2)⁻¹ := by
    apply setIntegral_mono_ae_restrict (g.mono_set sdiff_subset).norm
      ((Pushforward.double_integrable p t).const_mul 2)
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0:ℂ) r))] with z m u
    have v : r < ‖z‖ := lt_of_le_of_ne (le_of_not_gt (mt mem_ball_zero_iff.mpr m.2))
      (fun y ↦ u (by rw [mem_sphere,dist_zero_right,y]))
    have d : quad c z ∉ patch c 0 r := by
      rw [Cutoff.initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
      exact not_le.mpr (pow_lt_pow_left₀ v p.le (by decide))
    change ‖2/z^2 - start c i r z‖ ≤ 2*(‖z‖^2)⁻¹
    rw [start,absent d,mul_zero,sub_zero,norm_div,norm_pow,Complex.norm_two,div_eq_mul_inv]
  rw [setIntegral_sdiff measurableSet_ball g.norm (ball_subset_ball a),
    integral_const_mul,Pushforward.double_mass p a] at q
  linarith only [e,q]

public lemma exterior (u : r ≤ ‖critical i c‖)
    (v : r^2 * ‖dyn c i‖ ≤ ‖critical i c‖) (w : 4*‖critical i c‖ ≤ ‖z‖) :
    ‖Cutoff.residual c i r z‖ ≤ 16*‖critical i c‖*(‖z‖^3)⁻¹ := by
  have p := h.pos
  have m := p.trans_le u
  have d : quad c z ∉ patch c 0 r := by
    rw [Cutoff.initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    exact not_le.mpr (pow_lt_pow_left₀ (by linarith only [p,u,w]) p.le (by decide))
  have e : z ∉ patch c i r := by
    intro g
    have t := mem_closedBall.mp (h.outer l g)
    rw [dist_eq_norm] at t
    linarith only [m,t,w,v,norm_sub_norm_le z (critical i c)]
  rw [Cutoff.residual,start,absent d,mul_zero,sub_zero,absent e,add_zero,← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (by linarith only [w,m]) _)]
  exact defect_bound (by linarith only [m,w])

public lemma tail_estimate (u : r ≤ ‖critical i c‖)
    (v : r^2 * ‖dyn c i‖ ≤ ‖critical i c‖) (a : 4*‖critical i c‖ ≤ t) :
    (∫ z in ball 0 t \ ball 0 (4*‖critical i c‖), ‖Cutoff.residual c i r z‖) ≤ 8*π := by
  have m := h.pos.trans_le u
  have p : 0 < 4*‖critical i c‖ := by positivity
  have y := h.residual_integrable_to l (norm_pos_iff.mp m) t
  have b : (∫ z in ball 0 t \ ball 0 (4*‖critical i c‖), ‖Cutoff.residual c i r z‖) ≤
      ∫ z : ℂ in ball 0 t \ ball 0 (4*‖critical i c‖), 16*‖critical i c‖*(‖z‖^3)⁻¹ :=
    setIntegral_mono_on (y.mono_set sdiff_subset).norm
      ((Pushforward.triple_integrable p t).const_mul _)
      (measurableSet_ball.diff measurableSet_ball) (fun _ j ↦
        exterior h l u v (le_of_not_gt (mt mem_ball_zero_iff.mpr j.2)))
  rw [integral_const_mul] at b
  apply b.trans
  apply (mul_le_mul_of_nonneg_left (Pushforward.triple_mass p a) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

end Prefix

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
