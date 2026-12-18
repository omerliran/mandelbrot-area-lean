module

public import MandelbrotArea.QuadPrefixCosts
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
# An orbit-length independent estimate in terms of two ratios of radii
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

public lemma inside (u : r ≤ ‖critical i c‖)
    (v : r^2 * ‖dyn c i‖ ≤ ‖critical i c‖) :
    (∫ z in ball 0 (4*‖critical i c‖), ‖Cutoff.residual c i r z‖) ≤
      40*π + 4*π*Real.log (4*‖critical i c‖/r) +
        2*π*Real.log (20*‖critical i c‖/(r^2*‖dyn c i‖)) := by
  have p := h.pos
  have a := h.pos.trans_le u
  have y := norm_pos_iff.mp a
  have j := norm_pos_iff.mpr (h.regular l)
  let T := 4*‖critical i c‖
  have t : 0 < T := by unfold T; positivity
  let I := fun z ↦ 2/z^2 - start c i r z
  let L := fun z ↦ 1/(z-critical i c)^2 - principal c i i r z
  have w : IntegrableOn L (ball 0 T) := by
    simpa only [pole,zero_div,add_zero] using h.pole_integrable_to l le_rfl 0 T
  have b := h.initial_integrable_to l T
  have d := (Pushforward.diff_integrable (critical i c) T).const_mul ‖critical i c‖⁻¹
  have e : (∫ z in ball 0 T, ‖Cutoff.residual c i r z‖) ≤
      ∫ z in ball 0 T, ‖I z‖+‖L z‖+‖critical i c‖⁻¹ * ‖z⁻¹-(z-critical i c)⁻¹‖ := by
    apply setIntegral_mono_ae_restrict (h.residual_integrable_to l y T).norm
      ((b.norm.add w.norm).add d)
    apply ae_restrict_of_ae
    filter_upwards [Pushforward.ae_different 0,Pushforward.ae_different (critical i c)]
      with z a₀ b₀
    have m : Cutoff.residual c i r z = I z-L z+(critical i c)⁻¹*(z⁻¹-(z-critical i c)⁻¹) := by
      rw [Cutoff.residual,← localized y a₀ b₀,pole]
      unfold I L
      ring
    change ‖Cutoff.residual c i r z‖ ≤ ‖I z‖+‖L z‖+‖critical i c‖⁻¹*‖z⁻¹-(z-critical i c)⁻¹‖
    rw [m]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_inv]
    exact add_le_add (norm_sub_le _ _) le_rfl
  have b₀ : IntegrableOn (fun z ↦ ‖I z‖+‖L z‖) (ball 0 T) := b.norm.add w.norm
  rw [integral_add b₀ d,integral_add b.norm w.norm,integral_const_mul] at e
  have e₀ := initial_estimate h l (t:=T) (by unfold T; linarith only [a,u])
  have e₁ := terminal_estimate h l (d:=r^2*‖dyn c i‖/4) (by positivity) rfl
    (by linarith only [a,v])
  rw [show 5*‖critical i c‖/(r^2*‖dyn c i‖/4) = 20*‖critical i c‖/(r^2*‖dyn c i‖)
    by field_simp; ring] at e₁
  have e₂ := mul_le_mul_of_nonneg_left (Pushforward.near_diff (critical i c) t)
    (inv_nonneg.mpr a.le)
  rw [show ‖critical i c‖⁻¹ * (4*π*T) = 16*π by unfold T; field_simp; ring] at e₂
  unfold I L T at *
  linarith only [e,e₀,e₁,e₂]

public theorem allowance (u : r ≤ ‖critical i c‖)
    (v : r^2 * ‖dyn c i‖ ≤ ‖critical i c‖) (t : ℝ) :
    (∫ z in ball 0 t, ‖Cutoff.residual c i r z‖) ≤
      48*π + 4*π*Real.log (4*‖critical i c‖/r) +
        2*π*Real.log (20*‖critical i c‖/(r^2*‖dyn c i‖)) := by
  let T := max t (4*‖critical i c‖)
  have a := tail_estimate h l u v (le_max_right t _)
  have b := (h.residual_integrable_to l (norm_pos_iff.mp (h.pos.trans_le u)) T).norm
  rw [setIntegral_sdiff measurableSet_ball b (ball_subset_ball (le_max_right _ _))] at a
  have sub : ball (0:ℂ) t ⊆ ball 0 T := ball_subset_ball (le_max_left _ _)
  refine (setIntegral_mono_set b (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ e ↦ sub e)).trans ?_
  linarith only [a,inside h l u v]

end Prefix

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
