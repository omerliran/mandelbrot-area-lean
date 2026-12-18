module

public import MandelbrotArea.QuadCutPointwise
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

/-!
# A total error bound independent of the return time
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
namespace Cutoff

@[expose] public def allowance (K : ℝ) :=
  ((24+16*K^2)*(4*K)^2 + 16*K + 8)*π

namespace Tube
variable (h : Tube c n r R B) (s : Scale c n r K)
include h s

public lemma inner_mass :
    (∫ z in ball 0 (4*K*r), ‖residual c n r z‖) ≤
    ((24+16*K^2)*(4*K)^2 + 16*K)*π := by
  have k := s.pos
  have v := h.pos
  have p : 0 < 4*K*r := by positivity
  have a : IntegrableOn (fun _ ↦ (24+16*K^2)/r^2) (ball (0:ℂ) (4*K*r)) :=
    integrableOn_const measure_ball_lt_top.ne
  have u := (Pushforward.diff_integrable (critical n c) (4*K*r)).const_mul r⁻¹
  have e : (∫ z in ball 0 (4*K*r), ‖residual c n r z‖) ≤
      ∫ z in ball (0:ℂ) (4*K*r),
        (24+16*K^2)/r^2 + r⁻¹ * ‖z⁻¹-(z-critical n c)⁻¹‖ := by
    apply setIntegral_mono_ae_restrict (h.residual_integrable s.nz _).norm (a.add u)
    apply ae_restrict_of_ae
    filter_upwards [Pushforward.ae_different 0,Pushforward.ae_different (critical n c)]
      with z t w using h.near s t w
  rw [integral_add a u,setIntegral_const,Univalent.Cut.ball_area _ p.le,smul_eq_mul,
    integral_const_mul] at e
  refine e.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Pushforward.near_diff _ p) (inv_nonneg.mpr v.le))).trans ?_)
  exact le_of_eq (by field_simp; ring)

public lemma outer_mass (l : 4*K*r ≤ t) :
    (∫ z in ball 0 t \ ball 0 (4*K*r), ‖residual c n r z‖) ≤ 8*π := by
  have k := s.pos
  have v := h.pos
  have p : 0 < 4*K*r := by positivity
  have a : (∫ z in ball 0 t \ ball 0 (4*K*r), ‖residual c n r z‖) ≤
      ∫ z : ℂ in ball 0 t \ ball 0 (4*K*r), 16*r*(‖z‖^3)⁻¹ :=
    setIntegral_mono_on ((h.residual_integrable s.nz t).mono_set sdiff_subset).norm
      ((Pushforward.triple_integrable p t).const_mul _)
      (measurableSet_ball.diff measurableSet_ball)
      (fun _ m ↦ h.far s (le_of_not_gt (mt mem_ball_zero_iff.mpr m.2)))
  rw [integral_const_mul] at a
  apply a.trans
  apply (mul_le_mul_of_nonneg_left (Pushforward.triple_mass p l) (by positivity)).trans
  rw [← mul_div_assoc,div_le_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_right s.one (show 0 ≤ π*r by positivity)]

public theorem budget (t : ℝ) :
    (∫ z in ball 0 t, ‖residual c n r z‖) ≤ allowance K := by
  let T := max t (4*K*r)
  have a := h.outer_mass s (le_max_right t (4*K*r))
  rw [setIntegral_sdiff measurableSet_ball (h.residual_integrable s.nz _).norm
    (ball_subset_ball (le_max_right _ _))] at a
  have l : ball (0:ℂ) t ⊆ ball 0 T := ball_subset_ball (le_max_left _ _)
  refine (setIntegral_mono_set (h.residual_integrable s.nz T).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ e ↦ l e)).trans ?_
  unfold T allowance
  linarith only [a,h.inner_mass s]

end Tube

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
