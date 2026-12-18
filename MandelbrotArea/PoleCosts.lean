module

public import MandelbrotArea.NeutralScales
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A three-scale cost for the poles

Use three constant weights. The cost inside a fixed disk is only of
order m² although the largest of the weights is m⁶. No convergence of
an improper integral at a double pole is needed.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

@[expose] public def tube (q : ℕ) (x : ℕ → ℂ) (r : ℝ) : Set ℂ :=
  ⋃ i ∈ Finset.range q, ball (x i) r

@[expose] public def cost (q : ℕ) (x : ℕ → ℂ) (m : ℝ) (X : Set ℂ) : ℝ :=
  m^2*volume.real X +
  m^4*volume.real (X ∩ tube q x (2/m)) +
  m^6*volume.real (X ∩ tube q x (2/m^2))

variable {q : ℕ} {x : ℕ → ℂ} {r m : ℝ}

public lemma tube_area (q : ℕ) (x : ℕ → ℂ) (h : 0 ≤ r) (X : Set ℂ) :
    volume.real (X ∩ tube q x r) ≤ q*(r^2*π) := by
  have e (z : ℂ) : volume.real (ball z r) = r^2*π := by
    rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal h,ENNReal.coe_toReal,NNReal.coe_real_pi]
  rw [tube,inter_iUnion]
  simp_rw [inter_iUnion]
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range q, r^2*π := Finset.sum_le_sum fun i _ ↦
      (measureReal_mono inter_subset_right measure_ball_lt_top.ne).trans_eq (e (x i))
    _ = _ := by simp

public lemma measurable (q : ℕ) (x : ℕ → ℂ) (r : ℝ) :
    MeasurableSet (tube q x r) :=
  (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball).measurableSet

public theorem charge (q : ℕ) (x : ℕ → ℂ) (m : ℝ) : Charge (cost q x m) := by
  have a := Charge.ordinary.scale (show 0 ≤ m^2 by positivity)
  have b := (Charge.ordinary.restrict (measurable q x (2/m))).scale (show 0 ≤ m^4 by positivity)
  have c := (Charge.ordinary.restrict (measurable q x (2/m^2))).scale (show 0 ≤ m^6 by positivity)
  exact (a.plus b).plus c

public theorem total (q : ℕ) (x : ℕ → ℂ) (p : 0 < m) :
    cost q x m (closedBall 0 4) ≤ (16+8*q)*π*m^2 := by
  have z : volume.real (closedBall (0:ℂ) 4) = 16*π := by
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num),ENNReal.coe_toReal,NNReal.coe_real_pi]
    ring
  rw [cost,z]
  have b := tube_area q x (show 0 ≤ 2/m by positivity) (closedBall 0 4)
  have c := tube_area q x (show 0 ≤ 2/m^2 by positivity) (closedBall 0 4)
  refine (add_le_add (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ m^4)))
    (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ m^6))).trans_eq ?_
  field_simp
  ring

public lemma first_le {X : Set ℂ} :
    m^2*volume.real X ≤ cost q x m X := by
  unfold cost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

public lemma middle_le {X : Set ℂ} (h : X ⊆ tube q x (2/m)) :
    m^4*volume.real X ≤ cost q x m X := by
  rw [cost,inter_eq_self_of_subset_left h]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

public lemma last_le {X : Set ℂ} (h : X ⊆ tube q x (2/m^2)) :
    m^6*volume.real X ≤ cost q x m X := by
  rw [cost,inter_eq_self_of_subset_left h]
  exact le_add_of_nonneg_left (by positivity)

end NeutralCycle

end
end MandelbrotArea.Periods
