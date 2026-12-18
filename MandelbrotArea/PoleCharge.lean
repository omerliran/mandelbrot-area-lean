module

public import MandelbrotArea.CountableCharge
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite cost for a simple pole

Charge disks of radius R centered at the pole at the rate 1/R per
unit area. The dyadic sum is bounded independently of the pole.
One term pays for a disk that stays away from the pole.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

@[expose] public def rad (j : ℕ) : ℝ := 16*(1/2)^j

@[expose] public def rate (p : ℂ) (j : ℕ) (X : Set ℂ) :=
  (rad j)⁻¹ * volume.real (X ∩ ball p (rad j))

@[expose] public def cost (p : ℂ) (X : Set ℂ) := ∑' j, rate p j X

public lemma rate_charge (p : ℂ) (j : ℕ) : Charge (rate p j) :=
  (Charge.ordinary.restrict measurableSet_ball).scale (by unfold rad; positivity)

public lemma area (z : ℂ) (h : 0 ≤ r) : volume.real (ball z r) = r^2*π := by
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h,ENNReal.coe_toReal,NNReal.coe_real_pi]

public lemma bound (p : ℂ) (X : Set ℂ) (j : ℕ) : rate p j X ≤ rad j * π := by
  have l : 0 < rad j := by unfold rad; positivity
  unfold rate
  have e : volume.real (X ∩ ball p (rad j)) ≤ volume.real (ball p (rad j)) :=
    measureReal_mono inter_subset_right measure_ball_lt_top.ne
  rw [area p l.le] at e
  refine (mul_le_mul_of_nonneg_left e (inv_nonneg.mpr l.le)).trans_eq ?_
  field_simp

public lemma total : HasSum (fun j ↦ rad j * π) (32*π) := by
  have s := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left 16).mul_right π
  norm_num [rad] at s ⊢
  exact s

public lemma finite (p : ℂ) (X : Set ℂ) : Summable fun j ↦ rate p j X :=
  .of_nonneg_of_le (fun j ↦ (rate_charge p j).nonneg _) (bound p X) total.summable

public lemma cost_charge (p : ℂ) : Charge (cost p) := series (rate_charge p) (finite p)

public lemma cost_bound (p : ℂ) (X : Set ℂ) : cost p X ≤ 32*π :=
  ((finite p X).tsum_le_tsum (bound p X) total.summable).trans_eq total.tsum_eq

public lemma local_cost (h : 0 < dist z p) (v : dist z p ≤ 8)
    (l : r ≤ dist z p) (s : ball z r ⊆ X) :
    volume.real (ball z r) / dist z p ≤ 4 * cost p X := by
  obtain ⟨j,a,b⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < dist z p / 8 by positivity) (by linarith)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [pow_succ] at a
  have u : 2 * dist z p ≤ rad j := by unfold rad; linarith
  have k : rad j ≤ 4 * dist z p := by unfold rad; linarith
  have sub : ball z r ⊆ X ∩ ball p (rad j) := fun y hy ↦
    ⟨s hy,mem_ball.mpr ((dist_triangle y z p).trans_lt (by linarith [mem_ball.mp hy]))⟩
  have w := measureReal_mono (μ := volume) sub
    (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
  have t : rate p j X ≤ cost p X :=
    (finite p X).le_tsum j (fun i _ ↦ (rate_charge p i).nonneg X)
  apply le_trans _ (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 4))
  rw [rate,← div_eq_inv_mul,← mul_div_assoc,div_le_div_iff₀ h (show 0 < rad j by linarith)]
  exact (mul_le_mul w k (by linarith) measureReal_nonneg).trans_eq (by ring)

end
end MandelbrotArea.Periods.SummableOrbit
