module

public import MandelbrotArea.PoleCosts
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Paying for a univalent disk near double poles

If the center is within R of a pole and the disk image omits the pole,
the Koebe disk sits inside a disk of radius 2R around that pole.
The corresponding weight pays for the local value of the differential.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

@[expose] public def constant (q : ℕ) (b : ℕ → ℂ) (δ : ℝ) :=
  ∑ i ∈ Finset.range q, (1+‖b i‖)/δ^2

variable {q : ℕ} {x b : ℕ → ℂ} {δ m t r : ℝ} {z : ℂ}

public lemma constant_nn (q : ℕ) (b : ℕ → ℂ) (δ : ℝ) :
    0 ≤ constant q b δ := Finset.sum_nonneg fun _ _ ↦ by positivity

public lemma pole_size (y w : ℂ) (p : 0 < δ) (l : δ ≤ 1)
    (a : 1 ≤ t) (e : δ/t ≤ dist z y) :
    ‖pole y w z‖ ≤ (1+‖w‖)/δ^2 * t^2 := by
  have s : 0 < t := zero_lt_one.trans_le a
  rw [dist_eq_norm] at e
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_one,norm_pow,norm_div]
  have k := div_pos p s
  have m : δ/t ≤ 1 := (div_le_one_of_le₀ (l.trans a) s.le)
  have r : (δ/t)^2 ≤ ‖z-y‖ := le_trans (by nlinarith) e
  refine (add_le_add (one_div_le_one_div_of_le (sq_pos_of_pos k)
    (pow_le_pow_left₀ k.le e 2)) (div_le_div_of_nonneg_left (norm_nonneg w)
    (sq_pos_of_pos k) r)).trans_eq ?_
  field_simp

public lemma diff_size (b : ℕ → ℂ) (p : 0 < δ) (l : δ ≤ 1)
    (a : 1 ≤ t) (e : ∀ i < q, δ/t ≤ dist z (x i)) :
    ‖differential q x b z‖ ≤ constant q b δ * t^2 := by
  rw [differential,constant,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum
    fun i m ↦ pole_size _ _ p l a (e i (Finset.mem_range.mp m)))

public lemma in_tube
    (h : ∀ i < q, x i ∉ ball z r) (_p : 0 < δ) (l : δ ≤ 1) (v : 0 < t)
    (e : ¬ ∀ i < q, δ/t ≤ dist z (x i)) : ball z r ⊆ tube q x (2/t) := by
  push Not at e
  obtain ⟨i,u,k⟩ := e
  have a := h i u
  rw [mem_ball,dist_comm,not_lt] at a
  have j := div_le_div_of_nonneg_right l v.le
  refine (ball_subset_ball' ?_).trans
    (subset_iUnion₂_of_subset i (Finset.mem_range.mpr u) Subset.rfl)
  linarith [show 2/t=1/t+1/t by ring]

@[expose] public def Controlled (q : ℕ) (x b : ℕ → ℂ) (Q : ℂ → ℂ) : Prop :=
  ∀ ⦃δ t : ℝ⦄ ⦃z : ℂ⦄, 0 < δ → δ ≤ 1 → 1 ≤ t → (∀ i < q, δ/t ≤ dist z (x i)) →
    ‖Q z‖ ≤ constant q b δ * t^2

public lemma local_cost {Q : ℂ → ℂ} (uQ : Controlled q x b Q) (p : 0 < δ) (l : δ ≤ 1)
    (v : 1 ≤ m) (h : ∀ i < q, x i ∉ ball z r)
    (sep : ∀ i < q, δ/m^3 ≤ dist z (x i)) :
    ‖Q z‖ * volume.real (ball z r) ≤
      constant q b δ * cost q x m (ball z r) := by
  have y := zero_lt_one.trans_le v
  have k := constant_nn q b δ
  by_cases a : ∀ i < q, δ/m ≤ dist z (x i)
  · have e := mul_le_mul_of_nonneg_right (uQ p l v a)
      (show 0 ≤ volume.real (ball z r) from measureReal_nonneg)
    rw [mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_left first_le k)
  by_cases u : ∀ i < q, δ/m^2 ≤ dist z (x i)
  · have e := mul_le_mul_of_nonneg_right (uQ p l (one_le_pow₀ v) u)
      (show 0 ≤ volume.real (ball z r) from measureReal_nonneg)
    rw [← pow_mul,mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_left (middle_le (in_tube h p l y a)) k)
  · have e := mul_le_mul_of_nonneg_right (uQ p l (one_le_pow₀ v) sep)
      (show 0 ≤ volume.real (ball z r) from measureReal_nonneg)
    rw [← pow_mul,mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_left (last_le (in_tube h p l (by positivity) u)) k)

end NeutralCycle

end
end MandelbrotArea.Periods
