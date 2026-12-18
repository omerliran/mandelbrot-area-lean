module

public import MandelbrotArea.CutImage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Accounting for the area and the conformal radius
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent.Cut
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


open MeasureTheory

@[expose] public def area (f : ℂ → ℂ) (R : ℝ) :=
  volume.real (f '' ball 0 1) / (R^2 * π)

public lemma area_nn (f : ℂ → ℂ) (R : ℝ) : 0 ≤ area f R := by
  unfold area
  positivity

public lemma ball_area (z : ℂ) (h : 0 ≤ r) : volume.real (ball z r) = r^2*π := by
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h,ENNReal.coe_toReal,NNReal.coe_real_pi]

public lemma area_bound (p : 0 < R) (m : MapsTo f (ball 0 1) (ball 0 (1024*R))) :
    area f R ≤ 1048576 := by
  have u := measureReal_mono (μ:=volume) m.image_subset measure_ball_lt_top.ne
  rw [ball_area _ (by positivity)] at u
  rw [area,div_le_iff₀ (by positivity)]
  linarith

public lemma Trim.area_loss (h : Trim v g) (b : Sheet f) (l : ‖v‖ < 1)
    (p : 0 < R) (m : MapsTo f (ball 0 1) (ball 0 M)) :
    area (f ∘ g) R + (radius f v / R)^2 ≤ area f R := by
  obtain ⟨d,s⟩ := h.removed b l
  have u := measure_ne_top_of_subset m.image_subset (measure_ball_lt_top (μ:=volume)).ne
  have t := measureReal_mono s u
  have y : 0 ≤ radius f v := by unfold radius; have := sub_pos.mpr l; positivity
  rw [measureReal_union d measurableSet_ball
    (measure_ne_top_of_subset (subset_union_left.trans s) u) measure_ball_lt_top.ne,
    ball_area _ y] at t
  unfold area
  have := Real.pi_pos
  field_simp
  linarith

public lemma Trim.deriv_loss (h : Trim v g) (b : Sheet f)
    (m : MapsTo f (ball 0 1) (ball 0 (1024*R))) (e : f 0 = 0) :
    ‖deriv f 0‖ - ‖deriv (f ∘ g) 0‖ ≤ 2048*R*(1-‖v‖)^2 := by
  rw [h.change b]
  linarith only [mul_le_mul_of_nonneg_left h.loss (norm_nonneg (deriv f 0)),
    mul_le_mul_of_nonneg_right (origin_bound b m e) (sq_nonneg (1-‖v‖))]

variable {α C : ℝ}

public lemma square_le (a : 1 < α) (q : α < 2) (p : 0 < C) (w : 0 ≤ r) (t : r^α ≤ C) :
    r^2 ≤ (1+C)*r^α := by
  rcases le_total r 1 with b|b
  · have g := Real.rpow_le_rpow_of_exponent_ge' w b (by linarith) q.le
    rw [Real.rpow_two] at g
    linarith [mul_nonneg p.le (Real.rpow_nonneg w α)]
  have g := Real.rpow_le_rpow_of_exponent_le b a.le
  rw [Real.rpow_one] at g
  linarith [pow_le_pow_left₀ w g 2, mul_le_mul_of_nonneg_right t (Real.rpow_nonneg w α)]

public theorem square_packing :
    ∃ C : ℝ, 0 < C ∧ ∀ {I F W}, Packing.Ordered I F W → ∑ i ∈ I, (W i)^2 ≤ C := by
  obtain ⟨α,C,a,q,p,g⟩ := Packing.packing
  refine ⟨(1+C)*C,by positivity,?_⟩
  intro I F W d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g d) (by positivity : 0 ≤ 1+C))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i t
  exact square_le a q p (d.pos i t) ((Finset.single_le_sum
    (f:=fun i ↦ (W i)^α) (fun j m ↦ Real.rpow_nonneg (d.pos _ m) _) t).trans (g d))

end
end MandelbrotArea.Univalent.Cut
