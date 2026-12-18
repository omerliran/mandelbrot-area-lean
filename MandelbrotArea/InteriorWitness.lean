module

public import MandelbrotArea.RegularArc
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Local area and center distance from regular access

Move a quarter of the continuation radius into the multiplier disk.
Koebe supplies an interior disk. The logarithmic growth estimate
then pays for the remaining distance to the component center.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc

variable {U : ↑components} {b c z : ℂ} {r : ℝ}

public lemma area_disk (p : 0 < r) (h : ball z r ⊆ U.val) :
    r^2 * π ≤ volume.real U.val := by
  have y := measureReal_mono (μ:=volume) h
    (measure_ne_top_of_subset (component_sub U) Interior.finite_M)
  rwa [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal p.le,ENNReal.coe_toReal,NNReal.coe_real_pi] at y

@[expose] public def AccessAt (U : ↑components) (c b : ℂ) (r : ℝ) :=
  RegularArc U b r ∧ dist c (extended U b) ≤ r*speed U b

namespace AccessAt

@[expose] public def innerRadius (U : ↑components) (b : ℂ) (r : ℝ) :=
  r*speed U b/32

@[expose] public def innerPoint (U : ↑components) (b : ℂ) (r : ℝ) :=
  extended U (hub b r)

variable (h : AccessAt U c b r)
include h

public lemma hub_mem : hub b r ∈ ball b r := by
  rw [mem_ball,h.1.toArc.distance]
  linarith [h.1.pos]

public lemma hub_inside : hub b r ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,h.1.toArc.norm_hub]
  linarith [h.1.pos]

public lemma positive : 0 < innerRadius U b r := by
  have p := h.1.pos
  have v := h.1.regular
  unfold innerRadius
  positivity

public lemma disk : ball (innerPoint U b r) (innerRadius U b r) ⊆ U.val := by
  have s : 0 < r/4 := by linarith [h.1.pos]
  have v := h.1.disk s (show ‖hub b r‖ + r/4 ≤ 1 by rw [h.1.toArc.norm_hub]; linarith)
    h.hub_mem
  rwa [show r/4*speed U b/8 = innerRadius U b r by unfold innerRadius; ring] at v

public lemma near : dist c (innerPoint U b r) ≤ 48*innerRadius U b r := by
  have v := h.1.offset h.hub_mem
  rw [h.1.toArc.distance,dist_comm] at v
  unfold innerPoint innerRadius
  linarith [h.2,dist_triangle c (extended U b) (extended U (hub b r))]

public theorem area : dist c (central U).val^2*π ≤
    (4608 - 2*Real.log (r/4))*volume.real U.val := by
  have v := Dirichlet.point_budget U (s:=r/4) (z:=hub b r)
    (by linarith [h.1.pos]) h.1.toArc.norm_hub.le
  rw [← restrict U h.hub_inside] at v
  let y := innerPoint U b r
  have x : dist y (central U).val^2*π ≤ volume.real U.val * (-Real.log (r/4)) := v
  have f := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg h.near 2) Real.pi_pos.le
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg
    (dist_triangle c y (central U).val) 2) Real.pi_pos.le
  change dist c y ^ 2 * π ≤ _ at f
  linarith only [f,t,x,area_disk h.positive h.disk,
    mul_nonneg (sq_nonneg (dist c y - dist y (central U).val)) Real.pi_pos.le]

public theorem linear {K : ℝ} (j : ℕ) (v : Real.exp (-(K*(j+1))) ≤ r) :
    dist c (central U).val^2*π ≤ (4614+2*K)*(j+1)*volume.real U.val := by
  refine h.area.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  have t := Real.log_le_log (Real.exp_pos _) v
  rw [Real.log_exp] at t
  rw [Real.log_div h.1.pos.ne' (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    Nat.cast_nonneg (α:=ℝ) j]

end AccessAt

public theorem access_coverage (V : ℕ → ↑components) (inj : Injective V)
    {K : ℝ} (p : 0 < K)
    (h : ∀ j, ∃ b r, AccessAt (V j) c b r ∧ Real.exp (-(K*(j+1))) ≤ r) :
    Ample c := by
  apply ample_of_area V inj (show 0 < 4614+2*K by positivity)
  intro j
  obtain ⟨_,_,t,y⟩ := h j
  exact t.linear j y

end NeutralCycle

end
end MandelbrotArea.Periods
