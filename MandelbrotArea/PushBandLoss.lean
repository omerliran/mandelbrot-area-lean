module

public import MandelbrotArea.PushBandCauchy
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
# Quantitative testing of the signed reciprocal derivatives by entire functions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

public lemma atom_upper (x d : ℂ) :
    (∫ z in ball (0:ℂ) 4, ‖d/(z-x)‖) ≤ 8*π*‖d‖ := by
  simp_rw [norm_div,div_eq_mul_inv]
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (pole_max x 0 (by norm_num : (0:ℝ) < 4)) (norm_nonneg d)]

namespace Orbit
variable (s : Orbit c n X D)
include s

public lemma direct_error (p : X 0 = c) (z : ℂ) :
    poles n X D z - pushed c n X D z =
      signed n D/(z-c) - D n/(z-X n) := by
  have e := s.error z
  rw [p] at e
  simp only [div_eq_mul_inv] at *
  linear_combination e

public lemma defect (p : X 0 = c) :
    (∫ z in ball (0:ℂ) 4, ‖poles n X D z - pushed c n X D z‖) ≤
      8*π*(‖signed n D‖+‖D n‖) := by
  have a := (atom c (signed n D) 0 4).norm
  have b := (atom (X n) (D n) 0 4).norm
  simp_rw [s.direct_error p]
  refine le_trans (b:=∫ z in ball (0:ℂ) 4, ‖signed n D/(z-c)‖+‖D n/(z-X n)‖) ?_ ?_
  · exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (a.add b)
      (Eventually.of_forall fun _ ↦ norm_sub_le _ _)
  rw [integral_add a b,mul_add]
  exact add_le_add (atom_upper _ _) (atom_upper _ _)

public lemma direct_loss (j : ‖c‖ ≤ 2) (p : X 0 = c) :
    (∫ z in band, ‖poles n X D z‖) ≤ 8*π*(‖signed n D‖+‖D n‖) := by
  exact (band_mass j s.transfer (poles_integrable n X D 4) (pushed_integrable c n X D)).trans (s.defect p)

public theorem sample_bound (j : ‖c‖ ≤ 2) (p : X 0 = c) (u : ∀ i < n, ‖X i‖ ≤ 2)
    (v : Differentiable ℂ P) (r : 0 ≤ A) (q : ∀ z ∈ closedBand, ‖P z‖ ≤ A) :
    ‖sample P n X D‖ ≤ 5*A*(‖signed n D‖+‖D n‖) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 7*π)
  apply le_trans (sample_cost u v q)
  apply le_trans (mul_le_mul_of_nonneg_left (s.direct_loss j p) (by positivity))
  linarith only [show 0 ≤ π*A*(‖signed n D‖+‖D n‖) by positivity]

end Orbit

end
end MandelbrotArea.Periods.Pushforward
