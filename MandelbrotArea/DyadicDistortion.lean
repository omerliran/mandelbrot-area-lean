module

public import MandelbrotArea.CenterIntervals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform real distortion along the center intervals

The estimate on curvature has the preceding return in the denominator.
That return stays bounded below by a multiple of the final height,
even at the left endpoint where the new return is zero.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

namespace Branch

variable {j : ℕ} {a t x : ℝ}

public lemma prior (d : Branch (j+1) a t) (b : x ∈ Icc a t) :
    p (j+1) t ≤ 2*p j x := by
  have m : MonotoneOn (fun u ↦ p (j+1) u - (14/25)*p j u) (Icc a t) := by
    apply rise
    intro u hu
    obtain ⟨v,w⟩ := (d.history _ hu).previous
    exact ⟨_,(p_deriv (j+1) u).fun_sub ((p_deriv j u).const_mul _),
      sub_nonneg.mpr (v.forward w.nn)⟩
  have y := right_mem_Icc.mpr d.lt.le
  have l := m b y b.2
  dsimp at l
  linarith [(d.history _ y).previous.2.bound,(d.history _ b).previous.2.nn,
    (d.history _ y).previous.1.pos]

variable (d : Branch j a t)
include d

public theorem scaled (b : x ∈ Icc a t) : p j t * |k j x 0| ≤ 4000 * H j x ^ 2 := by
  cases j with
  | zero => norm_num [k,H,h]
  | succ j =>
    obtain ⟨v,w⟩ := (d.history _ b).previous
    linarith [v.curvature w,mul_le_mul_of_nonneg_right (d.prior b) (abs_nonneg (k (j+1) x 0))]

public lemma height : 0 < p j t := d.pos t ⟨d.lt,le_rfl⟩

public lemma growth : MonotoneOn (p j) (Icc a t) :=
  rise fun _ hu ↦ ⟨_,p_deriv _ _,(d.history _ hu).speed.le⟩

public lemma offset :
    MonotoneOn (fun u ↦ Real.log (H j u) + (4000/p j t)*p j u) (Icc a t) := by
  apply rise
  intro u hu
  have v := (d.history _ hu).speed
  refine ⟨_,((H_deriv j u).log v.ne').fun_add ((p_deriv j u).const_mul _),?_⟩
  have q := d.height
  field_simp
  linarith [d.scaled hu,mul_le_mul_of_nonneg_left (neg_le_abs (k j u 0)) q.le]

public theorem distortion (b : x ∈ Icc a t) : H j a ≤ Real.exp 4000 * H j x := by
  have v := (d.history _ b).speed
  have k := d.offset (left_mem_Icc.mpr d.lt.le) b b.1
  dsimp at k
  rw [d.root,mul_zero,add_zero] at k
  have h := mul_le_mul_of_nonneg_left (d.growth b (right_mem_Icc.mpr d.lt.le) b.2)
    (div_nonneg (by norm_num : (0:ℝ) ≤ 4000) d.height.le)
  rw [div_mul_cancel₀ _ d.height.ne'] at h
  rw [← Real.log_le_log_iff d.H_pos (mul_pos (Real.exp_pos _) v),Real.log_mul
    (Real.exp_pos _).ne' v.ne',Real.log_exp]
  linarith

public theorem distance : (t-a) * H j a ≤ Real.exp 4000 * p j t := by
  have v : MonotoneOn (fun x ↦ Real.exp 4000 * p j x - x * H j a) (Icc a t) := by
    apply rise
    intro x hx
    exact ⟨_,((p_deriv j x).const_mul _).fun_sub ((hasDerivAt_id' x).mul_const _),
      by linarith [d.distortion hx]⟩
  have k := v (left_mem_Icc.mpr d.lt.le) (right_mem_Icc.mpr d.lt.le) d.lt.le
  dsimp at k
  rw [d.root] at k
  linarith

public theorem combined (r : Ratio j t) :
    (t-a)*(2*m j a 0*H j a) ≤ 4*Real.exp 4000 := by
  have u := mul_le_mul_of_nonneg_right d.distance
    (d.history _ (left_mem_Icc.mpr d.lt.le)).slope.le
  linarith [mul_le_mul_of_nonneg_left (d.m_bound r) (Real.exp_nonneg 4000),
    Real.exp_pos 4000]

end Branch

end
end MandelbrotArea.Periods.Doubling
