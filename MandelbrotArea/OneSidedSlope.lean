module

public import MandelbrotArea.IntervalScale
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# An endpoint derivative estimate allowing signed curvature

An upper bound on the second derivative in units of the squared
first derivative suffices. This bound is only needed at points of
positive slope. The proof applies the mean value theorem twice.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {f g : ℝ → ℝ} {c a k : ℝ}

public lemma high_decline (d : Continuous g) (p : 0 < g a)
    (h : ∀ t ∈ Ioo c a, 0 < g t → ∃ v, HasDerivAt g v t ∧ v ≤ 0)
    {x : ℝ} (v : x ∈ Icc c a) : g a ≤ g x := by
  by_contra! b
  obtain ⟨m,f,l⟩ := exists_between (show max 0 (g x) < g a from max_lt p b)
  let S := Icc x a ∩ {t | g t ≤ m}
  have z : IsCompact S := isCompact_Icc.inter_right (isClosed_le d continuous_const)
  obtain ⟨y,hy,r⟩ := z.exists_isMaxOn
    ⟨x,⟨le_rfl,v.2⟩,((le_max_right _ _).trans_lt f).le⟩ continuousOn_id
  have t : y < a := lt_of_le_of_ne hy.1.2 (fun e ↦ l.not_ge (e ▸ (show g y ≤ m from hy.2)))
  have k (i : ℝ) (hi : i ∈ interior (Icc y a)) : ∃ v, HasDerivAt g v i ∧ v ≤ 0 := by
    rw [interior_Icc] at hi
    have pos : m < g i := by
      by_contra! e
      exact hi.1.not_ge (r ⟨⟨hy.1.1.trans hi.1.le,hi.2.le⟩,e⟩)
    exact h i ⟨(v.1.trans hy.1.1).trans_lt hi.1,hi.2⟩
      ((le_max_left _ _).trans_lt (f.trans pos))
  have j : AntitoneOn g (Icc y a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) d.continuousOn
      (fun i hi ↦ (k _ hi).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
    intro i hi
    obtain ⟨_,e,z⟩ := k _ hi
    rwa [e.deriv]
  exact l.not_ge ((j (left_mem_Icc.mpr t.le) (right_mem_Icc.mpr t.le) t.le).trans hy.2)

public theorem endpoint_bound (t : c < a) (p : 0 < k)
    (d : ∀ x, HasDerivAt f (g x) x) (e : Continuous g)
    (z : f a = 0) (s : 0 < g a)
    (h : ∀ x ∈ Ioo c a, 0 < g x → ∃ b, HasDerivAt g b x ∧ b ≤ k*(g x)^2) :
    (a-c)*g a ≤ (Real.exp (-(k*f c))-1)/k := by
  let F := fun x ↦ Real.exp (-(k*f x))
  let D := fun x ↦ F x*g x
  have a0 : F a = 1 := by simp [F,z]
  have r : D a = g a := by simp [D,a0]
  have dp (x : ℝ) : 0 < F x := Real.exp_pos _
  have w (x : ℝ) : HasDerivAt F (-(k*D x)) x := by
    apply ((d x).const_mul k).neg.exp.congr_deriv
    simp only [D,F,Pi.neg_apply]; ring
  have b : ∀ x ∈ Ioo c a, 0 < D x → ∃ v, HasDerivAt D v x ∧ v ≤ 0 := by
    intro x hx v
    obtain ⟨u,l,j⟩ := h x hx (pos_of_mul_pos_right v (dp x).le)
    refine ⟨_,(w x).mul l,?_⟩
    unfold D
    linarith [mul_le_mul_of_nonneg_left j (dp x).le]
  have o : Continuous D :=
    (continuous_iff_continuousAt.mpr (fun x ↦ (w x).continuousAt)).mul e
  obtain ⟨x,hx,v⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ -(k*D x)) t
    (fun x _ ↦ (w x).continuousAt.continuousWithinAt) (fun x _ ↦ w x)
  have l := high_decline o (r.trans_gt s) b (Ioo_subset_Icc_self hx)
  rw [r] at l
  rw [a0,eq_div_iff (sub_ne_zero.mpr t.ne')] at v
  rw [le_div_iff₀ p]
  change (a-c)*g a*k ≤ F c-1
  linarith [mul_le_mul_of_nonneg_left l (mul_pos p (sub_pos.mpr t)).le]

end RealBounds

end
end MandelbrotArea.Periods.Renorm
