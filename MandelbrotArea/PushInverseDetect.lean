module

public import MandelbrotArea.PushInverseArea
public import MandelbrotArea.PushPeak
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
# A lower bound for the reciprocal moment isolated by a gap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm
namespace Nearby

public lemma isolated_sample (l : 0 < n) (d : D 0 = 1) (b : X 0 = c)
    (v : 0 < dist c y) (p : 0 < L) (q : ∀ i, 0 < i → i < n → L*dist c y ≤ dist (X i) y)
    (u : 2*total n D ≤ L^(k+1)) :
    1 ≤ 2 * dist c y ^ (k+1) * ‖sample (test y k) n X D‖ := by
  let F (z : ℂ) := (c-y)^(k+1) * test y k z
  have g : F (X 0) = 1 := by
    unfold F
    rw [b,test,← mul_div_assoc,mul_one,div_self]
    exact pow_ne_zero _ (sub_ne_zero.mpr (dist_pos.mp v))
  have h (i) (a : 0 < i) (j : i < n) : ‖F (X i)‖ ≤ 1/L^(k+1) := by
    have e := q i a j
    have r := (mul_pos p v).trans_le e
    unfold F
    rw [norm_mul,norm_pow,test,norm_div,norm_one,norm_pow,← dist_eq_norm,
      ← dist_eq_norm,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) e _
  have a := sample_first d l g (by positivity) h
  have e : sample F n X D = (c-y)^(k+1) * sample (test y k) n X D := by
    rw [sample,sample,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [e,norm_mul,norm_pow,← dist_eq_norm] at a
  have w : 1/L^(k+1) * total n D ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [u]
  linarith only [a,w]

public lemma crowded (s : Orbit c n X D) (j : ‖c‖ ≤ 2) (b : X 0 = c)
    (l : 0 < n) (p : 0 < r) (e : 4*r < dist c y) (d : 1 ≤ L)
    (q : ∀ i, 0 < i → i < n → L*dist c y ≤ dist (X i) y)
    (u : 2*total n D ≤ L^(k+1))
    (h : ball y (4*r) ⊆ gone c m) :
    (3*r)^k*r^2 ≤ 3*m*dist c y^(k+1)*(‖signed n D‖+‖D n‖) := by
  have v : 0 < dist c y := (by positivity : 0 < 4*r).trans e
  have a (i) (t : i < n) : 4*r < dist (X i) y := by
    rcases i.eq_zero_or_pos with rfl|w
    · exact b.symm ▸ e
    exact e.trans_le ((le_mul_of_one_le_left v.le d).trans (q i w t))
  have g : localize y r '' band ⊆ gone c m := by
    rintro _ ⟨z,hz,rfl⟩
    apply h
    rw [mem_ball,localize_dist p,mul_comm (4:ℝ)]
    exact mul_lt_mul_of_pos_left hz.2 p
  have f := (on_band p a D k).trans ((setIntegral_mono_set
    ((poles_integrable n X D 4).mono_set (show gone c m ⊆ ball 0 4 from sdiff_subset)).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ r ↦ g r)).trans
    (s.exit_mass j b m))
  have i := isolated_sample l s.start b v (zero_lt_one.trans_le d) q u
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 7*π)
  linarith only [mul_le_mul_of_nonneg_left i (by positivity : 0 ≤ 7*π*(3*r)^k*r^2),
    mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ dist c y ^ (k+1)),
    show 0 ≤ π*m*dist c y^(k+1)*(‖signed n D‖+‖D n‖) by positivity]

end Nearby

end
end MandelbrotArea.Periods.Pushforward
