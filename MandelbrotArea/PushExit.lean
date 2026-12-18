module

public import MandelbrotArea.PushSurvive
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

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# An escape estimate linear in the number of iterates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

public lemma gone_mass (j : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4)) (m : ℕ) :
    (∫ z in gone c m, ‖H z‖) ≤ (m:ℝ) * ∫ z in ball (0:ℂ) 4, ‖H z - G z‖ := by
  rw [gone,setIntegral_sdiff (remain_measurable c m) u.norm (remain_subset j m)]
  induction m with
  | zero => simp [remain]
  | succ m ih =>
    have e := selected_mass j s u v m
    have a := u.mono_set (remain_subset j m)
    have b := v.mono_set (remain_subset j m)
    have t : (∫ z in remain c m, ‖H z‖ - ‖G z‖) ≤ ∫ z in ball (0:ℂ) 4, ‖H z-G z‖ :=
      (setIntegral_mono_on (a.norm.sub b.norm) (a.sub b).norm (remain_measurable c m)
        (fun _ _ ↦ norm_sub_norm_le _ _)).trans
        (setIntegral_mono_set (u.sub v).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ h ↦ remain_subset j _ h))
    rw [integral_sub a.norm b.norm] at t
    push_cast;linarith only [e,t,ih]

public lemma Orbit.exit_mass (s : Orbit c n X D) (j : ‖c‖ ≤ 2) (p : X 0 = c) (m : ℕ) :
    (∫ z in gone c m, ‖poles n X D z‖) ≤ (m:ℝ) * (8*π*(‖signed n D‖+‖D n‖)) := by
  apply (gone_mass j s.transfer (poles_integrable _ _ _ _) (pushed_integrable _ _ _ _) m).trans
  exact mul_le_mul_of_nonneg_left (s.defect p) (Nat.cast_nonneg _)

end
end MandelbrotArea.Periods.Pushforward
