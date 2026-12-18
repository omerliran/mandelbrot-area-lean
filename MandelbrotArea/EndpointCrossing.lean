module

public import MandelbrotArea.EndpointPolynomial
public import MandelbrotArea.DyadicCoverage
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

/-!
# The upper endpoint crosses the next upper endpoint

Split the normalized return at three inputs. A secant estimate
controls the first portion. Apply opposite tangent bounds on the
next two portions. The polynomial certificate relates their lengths.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

namespace Shape

variable {j : ℕ} {t x y : ℝ} (d : Shape j t)
include d

public lemma secant (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) (l : x ≤ y) :
    (1-F j t y)*x ≤ (1-F j t x)*y := by
  have s : AntitoneOn (fun z ↦ F j t z + V j t x*z) (Icc 0 x) := by
    apply fall
    intro z hz
    have g := d.V_anti (Icc_subset_Icc_right a.2 hz) a hz.2
    exact ⟨_,(d.F_deriv z).fun_add ((hasDerivAt_id' z).const_mul _),by linarith⟩
  have r : MonotoneOn (fun z ↦ F j t z + V j t x*z) (Icc x y) := by
    apply rise
    intro z hz
    have g := d.V_anti a (Icc_subset_Icc a.1 b.2 hz) hz.1
    exact ⟨_,(d.F_deriv z).fun_add ((hasDerivAt_id' z).const_mul _),by linarith⟩
  have u := s (left_mem_Icc.mpr a.1) (right_mem_Icc.mpr a.1) a.1
  have v := r (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  dsimp at u v
  rw [d.at_zero] at u
  linarith [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr l),mul_le_mul_of_nonneg_right v a.1]

public lemma F_at_ratio (a : ratio j t = 42/100) :
    F j t ((42/100)^2) ∈ Icc (27/40:ℝ) (3/4) := by
  have r : Ratio j t := by
    have v := d.ratio_eq
    rw [a] at v
    exact ⟨(mul_pos (by norm_num) d.pos).le.trans_eq v,v.ge⟩
  have b : p j t^2*(42/100)^2 ∈ segment (j+1) t := by
    refine ⟨by positivity,?_⟩
    rw [← d.ratio_eq,a,mul_pow,mul_comm]
  have l := (d.location r b).1
  rw [← d.unit_height] at l
  have u := d.secant (by norm_num : (42/100:ℝ)^2 ∈ Icc (0:ℝ) 1)
    (right_mem_Icc.mpr zero_le_one) (by norm_num)
  rw [at_one,a] at u
  exact ⟨(mul_le_mul_iff_left₀ d.pos).mp (by linarith),by linarith⟩

public lemma drop_required (a : ratio j t = 42/100)
    (f : F j t ((42/100)^2) = x) :
    requirement x ≤ F j t (x^2)+42/100 + V j t (x^2)*(x^2-42/100) := by
  have r : Ratio j t := by
    have v := d.ratio_eq
    rw [a] at v
    exact ⟨(mul_pos (by norm_num) d.pos).le.trans_eq v,v.ge⟩
  have q : x ∈ Icc (27/40:ℝ) (3/4) := f ▸ d.F_at_ratio a
  have e : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [q.1,q.2]⟩
  have k : (42/100:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have u := d.secant (by norm_num : (42/100:ℝ)^2 ∈ Icc (0:ℝ) 1) k (by norm_num)
  rw [f] at u
  have b := d.V_reverse k e (by nlinarith [q.1])
  have v := d.V_anti (left_mem_Icc.mpr zero_le_one) k k.1
  have c : V j t (42/100) ≤ 183/100 := v.trans (by rw [V,mul_zero]; exact (d.m0 r).2)
  unfold requirement
  linarith [mul_le_mul_of_nonneg_right c (sq_nonneg (x^2-42/100)),sq_nonneg (x^2-42/100)]

public theorem crossing (a : ratio j t = 42/100) :
    42/100 * p (j+1) t ≤ p (j+2) t := by
  let x := F j t ((42/100)^2)
  have q : x ∈ Icc (27/40:ℝ) (3/4) := d.F_at_ratio a
  have e : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [q.1,q.2]⟩
  have l : V j t (x^2)*gain x ≤ F j t (x^2)+42/100 := by
    have u := d.V_drop e (right_mem_Icc.mpr zero_le_one) e.2
    rw [at_one,a,sub_neg_eq_add] at u
    exact u
  have h := threshold q.1 q.2 (d.drop_required a rfl) l
  have s := d.ratio_eq
  rw [a] at s
  have f : p j t*x = G j t (p (j+1) t ^ 2) := by
    dsimp [x]
    rw [d.unit_height,← s,mul_pow,mul_comm]
  have z : p (j+2) t = p j t*F j t (x^2) := by
    rw [d.unit_height,← mul_pow,f,p_next (j+1),G]
    ring
  rw [z,← s]
  linarith [mul_le_mul_of_nonneg_left h d.pos.le]

end Shape

end
end MandelbrotArea.Periods.Doubling
