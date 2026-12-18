module

public import MandelbrotArea.PushBackground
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
# Controlling the error by the two endpoints and one signed sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

variable {X D : ℕ → ℂ}

public lemma upper_cost (a b : ℂ) {x y : ℂ} (j : ‖c‖ ≤ 2) (p : ‖x‖ ≤ 2) (q : ‖y‖ ≤ 2) :
    (∫ z in ball (0:ℂ) 4,
      ‖a*(z-c)⁻¹ + ((z-x)⁻¹-(z-c)⁻¹) + b*(z⁻¹-(z-y)⁻¹)‖) ≤
      4*π * (2*‖a‖ + penalty ‖c-x‖ + ‖b‖ * penalty ‖y‖) := by
  let f (z : ℂ) := ‖a‖ * ‖z-c‖⁻¹
  let g (z : ℂ) := ‖(z-x)⁻¹-(z-c)⁻¹‖
  let h (z : ℂ) := ‖b‖ * ‖z⁻¹-(z-y)⁻¹‖
  have u : IntegrableOn f (ball 0 4) := (pole_integrable c 0 4).const_mul _
  have v : IntegrableOn g (ball 0 4) :=
    ((inv_integrable x 0 4).sub (inv_integrable c 0 4)).norm
  have w : IntegrableOn h (ball 0 4) := (diff_integrable _ 4).const_mul _
  have t : IntegrableOn (fun z ↦ f z + g z) (ball 0 4) := u.add v
  refine le_trans (b := ∫ z in ball (0:ℂ) 4, (f z+g z)+h z) ?_ ?_
  · refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (t.add w) ?_
    filter_upwards with z
    change _ ≤ f z + g z + h z
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · unfold f g
      rw [norm_mul,norm_inv]
    · unfold h
      rw [norm_mul]
  rw [integral_add t w,integral_add u v]
  unfold f g h
  rw [integral_const_mul,integral_const_mul]
  have d := shift_pair (a:=0) (by norm_num) q
  simp only [sub_zero] at d
  linarith only [mul_le_mul_of_nonneg_left (pole_max c 0 (by norm_num : (0:ℝ) < 4))
    (norm_nonneg a),shift_pair p j,mul_le_mul_of_nonneg_left d (norm_nonneg b)]

/-- No summability, repulsion or lower bound on the distances between
the points of the finite orbit is required. -/
public theorem Orbit.bound (s : Orbit c n X D) (j : ‖c‖ ≤ 2)
    (p : ‖X 0‖ ≤ 2) (q : ‖X n‖ ≤ 2) :
    ‖D n‖^2 ≤ 48 * total n D *
      (2*‖signed n D‖ + penalty ‖c-X 0‖ + ‖D n‖ * penalty ‖X n‖) := by
  have d := s.lower j
  simp_rw [s.error] at d
  have t := d.trans (mul_le_mul_of_nonneg_left (upper_cost (signed n D) (D n) j p q)
    (by unfold total; positivity))
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [t]

end
end MandelbrotArea.Periods.Pushforward
