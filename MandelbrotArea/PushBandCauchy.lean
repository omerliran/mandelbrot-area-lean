module

public import MandelbrotArea.PushBandPolar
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
# All holomorphic moments are detected by the exterior mass
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

@[expose] public def sample (P : ℂ → ℂ) (n : ℕ) (X D : ℕ → ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, D i * P (X i)

public lemma avoid_band (h : ‖x‖ ≤ 2) (u : z ∈ closedBand) : z-x ≠ 0 := by
  intro e
  rw [← sub_eq_zero.mp e] at h
  linarith [show 3 ≤ ‖z‖ from u.1]

public lemma poles_continuous (u : ∀ i < n, ‖X i‖ ≤ 2) :
    ContinuousOn (poles n X D) closedBand := by
  unfold poles
  exact continuousOn_finsetSum _ (fun i m ↦ continuousOn_const.div
    (continuousOn_id.sub continuousOn_const) (fun _ q ↦ avoid_band (u i (Finset.mem_range.mp m)) q))

public lemma sample_average (u : ∀ i < n, ‖X i‖ ≤ 2)
    (v : Differentiable ℂ P) (p : 3 < r) :
    Real.circleAverage (fun z ↦ z * P z * poles n X D z) 0 r = sample P n X D := by
  let f (i : ℕ) (z : ℂ) := ((z-0)/(z-X i)) • (D i*P z)
  have a : (fun z ↦ z * P z * poles n X D z) = fun z ↦ ∑ i ∈ Finset.range n, f i z := by
    funext z
    rw [poles,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [f,smul_eq_mul,div_eq_mul_inv];ring
  have h : 0 ≤ r := by linarith
  have k (i) (m : i ∈ Finset.range n) : ‖X i‖ < r :=
    (u i (Finset.mem_range.mp m)).trans_lt (by linarith)
  have b (i) (m : i ∈ Finset.range n) : CircleIntegrable (f i) 0 r := by
    apply ContinuousOn.circleIntegrable h
    exact ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) (by
        rintro z l e
        have t : z = X i := sub_eq_zero.mp e
        rw [mem_sphere,dist_zero_right,t] at l
        exact (k i m).ne l)).smul (continuousOn_const.mul v.continuous.continuousOn)
  rw [a,Real.circleAverage_fun_sum b,sample]
  exact Finset.sum_congr rfl fun i m ↦ (differentiable_const (D i) |>.mul v).diffContOnCl.circleAverage_smul_div
    (mem_ball_zero_iff.mpr (by rw [abs_of_nonneg h];exact k i m))

public theorem sample_cost (u : ∀ i < n, ‖X i‖ ≤ 2) (v : Differentiable ℂ P)
    (q : ∀ z ∈ closedBand, ‖P z‖ ≤ A) :
    7*π * ‖sample P n X D‖ ≤ 4*A * ∫ z in band, ‖poles n X D z‖ := by
  let F := fun z ↦ z * P z * poles n X D z
  have a : ContinuousOn F closedBand :=
    (continuousOn_id.mul v.continuous.continuousOn).mul (poles_continuous u)
  have b := band_constant (a:=sample P n X D) a (fun _ m ↦ sample_average u v m.1)
  have k := norm_integral_le_integral_norm (μ:=volume.restrict band) F
  rw [b,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 7*π)] at k
  apply k.trans
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((a.integrableOn_compact closedBand_compact).mono_set band_closure).norm
    (((poles_integrable n X D 4).mono_set band_subset).norm.const_mul _) band_measurable
  intro z m
  simp only [F,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (band_closure m).2 (q z (band_closure m)) (norm_nonneg _) (by norm_num)) (norm_nonneg _)

end
end MandelbrotArea.Periods.Pushforward
