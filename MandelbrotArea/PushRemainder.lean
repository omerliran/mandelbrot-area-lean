module

public import MandelbrotArea.PushLinear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Integrating the quadratic remainder after a pole displacement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

variable {X D : ℕ → ℂ}

public lemma triple_integrable (p : 0 < r) (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ (‖z‖^3)⁻¹) (ball 0 R \ ball 0 r) := by
  have k : IsCompact (closedBall (0:ℂ) R \ ball 0 r) := (isCompact_closedBall _ _).diff isOpen_ball
  have u : ContinuousOn (fun z : ℂ ↦ (‖z‖^3)⁻¹) (closedBall 0 R \ ball 0 r) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro z m
    have v : r ≤ ‖z‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr m.2)
    exact (pow_pos (p.trans_le v) 3).ne'
  exact (u.integrableOn_compact k).mono_set (sdiff_subset_sdiff_left ball_subset_closedBall)

public lemma triple_mass (p : 0 < r) (k : r ≤ R) :
    (∫ z : ℂ in ball 0 R \ ball 0 r, (‖z‖^3)⁻¹) ≤ 2*π / r := by
  have e : ball (0:ℂ) R \ ball 0 r = ((norm : ℂ → ℝ) ⁻¹' Ico r R) := by
    ext z
    simp [and_comm]
  have t : Ioi 0 ∩ Ico r R = Ico r R :=
    inter_eq_right.mpr (fun _ h ↦ p.trans_le h.1)
  have v : 0 ∉ uIcc r R := by simp [uIcc_of_le k,not_le.mpr p]
  rw [e,planar (fun y ↦ (y^3)⁻¹) _ measurableSet_Ico,t,integral_Ico_eq_integral_Ioo,
    setIntegral_congr_fun (g:=fun x ↦ x^(-2:ℤ)) measurableSet_Ioo ?_,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le k,integral_zpow (Or.inr ⟨by decide, v⟩)]
  · have b := p.trans_le k
    norm_num
    field_simp
    linarith [Real.pi_pos]
  intro y h
  have := p.trans h.1
  norm_num
  field_simp

public lemma second_order (p : 0 < r) (l : ‖a‖ ≤ r) (k : 2*r ≤ ‖z‖) :
    ‖(z-a)⁻¹ - z⁻¹ - a*(z^2)⁻¹‖ ≤ 2 * r^2 * (‖z‖^3)⁻¹ := by
  have x : 0 < ‖z‖ := by linarith
  have t : ‖z‖ ≤ 2*‖z-a‖ := by linarith [norm_sub_norm_le z a]
  have v : 0 < ‖z-a‖ := by linarith
  have e : (z-a)⁻¹ - z⁻¹ - a*(z^2)⁻¹ = a^2/(z^2*(z-a)) := by
    have := norm_pos_iff.mp x
    have := norm_pos_iff.mp v
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_pow]
  field_simp
  calc
    ‖a‖ ^ 2 * ‖z‖ ≤ r^2 * (2 * ‖z-a‖) := by gcongr
    _ = _ := by ring

end
end MandelbrotArea.Periods.Pushforward
