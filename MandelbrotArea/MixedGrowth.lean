module

public import MandelbrotArea.PreimageHeight
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A mixed curvature estimate

A linear cost in the first derivative can be paid in units of
interval length. A quadratic cost can be paid in units of height.
The case of two zero costs gives the ordinary tangent inequality.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

public theorem mixed {f g : ℝ → ℝ} {B : ℝ} (l : c < a) (p : 0 ≤ k) (u : 0 ≤ K)
    (d : ∀ x ∈ Icc c a, HasDerivAt f (g x) x)
    (e : ContinuousOn g (Icc c a)) (z : f a = 0) (y : 0 < g a) (b : -B ≤ f c)
    (h : ∀ x ∈ Ioo c a, 0 < g x → ∃ m, HasDerivAt g m x ∧ m ≤ k*(g x)^2 + K*g x) :
    (a-c)*g a ≤ B * Real.exp (k*B + K*(a-c)) := by
  let F := fun x ↦ Real.exp (-(k*f x))
  let G := fun x ↦ F x*g x
  have v (x) : 0 < F x := Real.exp_pos _
  have o : G a = g a := by simp [G,F,z]
  have j (x) (hx : x ∈ Icc c a) : HasDerivAt F (-(k*G x)) x := by
    apply ((d x hx).const_mul k).neg.exp.congr_deriv
    dsimp only [G,F,Pi.neg_apply]
    ring
  have s : ContinuousOn G (Icc c a) :=
    ContinuousOn.mul (fun x hx ↦ (j x hx).continuousAt.continuousWithinAt) e
  have w (x) (hx : x ∈ Ioo c a) (r : 0 < G x) :
      ∃ m, HasDerivAt G m x ∧ m ≤ K*G x := by
    obtain ⟨m,h1,h2⟩ := h x hx (pos_of_mul_pos_right r (v _).le)
    refine ⟨_,(j x (Ioo_subset_Icc_self hx)).fun_mul h1,?_⟩
    unfold G
    linarith [mul_le_mul_of_nonneg_left h2 (v x).le]
  have t (x) (hx : x ∈ Icc c a) := growth l s (o.trans_gt y) w hx
  have pos (x) (hx : x ∈ Icc c a) : 0 < g x :=
    pos_of_mul_pos_right (pos_of_mul_pos_right ((o.trans_gt y).trans_le (t x hx))
      (Real.exp_pos _).le) (v _).le
  have dc : ContinuousOn f (Icc c a) := fun x hx ↦ (d x hx).continuousAt.continuousWithinAt
  have m : MonotoneOn f (Icc c a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) dc
      (fun x hx ↦ (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(d x (interior_subset hx)).deriv]
    exact (pos x (interior_subset hx)).le
  obtain ⟨x,hx,r⟩ := exists_hasDerivAt_eq_slope f g l dc (fun x hx ↦ d x (Ioo_subset_Icc_self hx))
  have yx := Ioo_subset_Icc_self hx
  have jx := t x yx
  rw [o] at jx
  rw [z,zero_sub,eq_div_iff (sub_ne_zero.mpr l.ne')] at r
  have v1 := b.trans (m (left_mem_Icc.mpr l.le) yx yx.1)
  have v2 : Real.exp (K*(a-x))*F x ≤ Real.exp (k*B + K*(a-c)) := by
    rw [show F x = _ from rfl,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left v1 p,mul_le_mul_of_nonneg_left hx.1.le u]
  have y1 := mul_le_mul_of_nonneg_left jx (sub_nonneg.mpr l.le)
  have y2 := mul_le_mul_of_nonneg_right v2 (mul_nonneg (pos x yx).le (sub_nonneg.mpr l.le))
  unfold G at y1
  linarith [mul_le_mul_of_nonneg_left (show g x*(a-c) ≤ B by linarith)
    (Real.exp_pos (k*B+K*(a-c))).le]

end
end MandelbrotArea.Rigidity.Segment
