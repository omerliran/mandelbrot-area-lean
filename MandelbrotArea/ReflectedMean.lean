module

public import MandelbrotArea.RealReturn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Endpoint estimates for a positive decreasing slope

Pair a point in a real interval with its reflection. One such pair
has sum of slopes exactly twice the mean. This controls the endpoint
derivatives with the factor 1 − B/2 from a logarithmic derivative bound.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

variable {a b : ℝ} {f : ℝ → ℝ}

public lemma rise (d : ∀ x ∈ Icc a b, ∃ u, HasDerivAt f u x ∧ 0 ≤ u) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx ↦ (d _ hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx ↦ (d _ (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
  intro x hx
  obtain ⟨u,g,t⟩ := d _ (interior_subset hx)
  rwa [g.deriv]

public lemma fall (d : ∀ x ∈ Icc a b, ∃ u, HasDerivAt f u x ∧ u ≤ 0) :
    AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx ↦ (d _ hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx ↦ (d _ (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
  intro x hx
  obtain ⟨u,g,t⟩ := d _ (interior_subset hx)
  rwa [g.deriv]

public lemma reflect {x : ℝ} (l : x ∈ Icc 0 a) : a-x ∈ Icc 0 a :=
  ⟨sub_nonneg.mpr l.2,sub_le_self _ l.1⟩

variable {g : ℝ → ℝ}

public lemma reflected_mean (p : 0 < a) (d : ∀ x, HasDerivAt f (-g x) x) :
    ∃ x ∈ Icc 0 a, (g x + g (a-x))*a = 2*(f 0-f a) := by
  let F (x : ℝ) := f (a-x) - f x
  have df (x : ℝ) : HasDerivAt F (g x+g (a-x)) x := by
    apply (((d (a-x)).comp x ((hasDerivAt_id' x).const_sub a)).sub (d x)).congr_deriv
    ring
  obtain ⟨x,l,e⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ g x + g (a-x)) p
    (fun x _ ↦ (df x).continuousAt.continuousWithinAt) (fun x _ ↦ df x)
  simp only [F,sub_zero,sub_self] at e
  exact ⟨x,Ioo_subset_Icc_self l,((eq_div_iff p.ne').mp e).trans (by ring)⟩

private lemma left (d : ∀ x, HasDerivAt f (-g x) x)
    (s : AntitoneOn g (Icc 0 a)) {x : ℝ} (l : x ∈ Icc 0 a) (b : x ≤ a-x) :
    f x + f (a-x) ≤ f 0 + f a := by
  have v : AntitoneOn (fun y ↦ f y + f (a-y)) (Icc 0 x) := by
    apply fall
    intro y hy
    have l' := Icc_subset_Icc_right l.2 hy
    refine ⟨_,(d y).fun_add ((d (a-y)).comp y ((hasDerivAt_id' y).const_sub a)),?_⟩
    linarith [s l' (reflect l') (by linarith [hy.2])]
  simpa using v (left_mem_Icc.mpr l.1) (right_mem_Icc.mpr l.1) l.1

public lemma reflected_chord (d : ∀ x, HasDerivAt f (-g x) x)
    (s : AntitoneOn g (Icc 0 a)) {x : ℝ} (l : x ∈ Icc 0 a) :
    f x + f (a-x) ≤ f 0 + f a := by
  rcases le_total x (a-x) with b|b
  · exact left d s l b
  simpa [add_comm] using left d s (reflect l) (by simpa using b)

public theorem slope_bounds {q : ℝ → ℝ} (p : 0 < a) (bp : 0 ≤ b)
    (d : ∀ x, HasDerivAt f (-g x) x) (m : ∀ x, HasDerivAt g (-q x) x)
    (s : AntitoneOn g (Icc 0 a)) (l : ∀ x ∈ Icc 0 a, a*q x ≤ b*g x) :
    (1-b/2)*g 0*a ≤ f 0-f a ∧ f 0-f a ≤ g 0*a ∧
      (1-b/2)*(f 0-f a) ≤ g a*a ∧ g a*a ≤ f 0-f a := by
  have o := left_mem_Icc.mpr p.le
  have u := right_mem_Icc.mpr p.le
  have first (x : ℝ) (hx : x ∈ Icc 0 a) : a*g 0-b*g 0*x ≤ a*g x := by
    have h : MonotoneOn (fun y ↦ a*g y + b*g 0*y) (Icc 0 a) := by
      apply rise
      intro y hy
      refine ⟨_,((m y).const_mul a).fun_add ((hasDerivAt_id' y).const_mul (b*g 0)),?_⟩
      linarith [l y hy,mul_le_mul_of_nonneg_left (s o hy hy.1) bp]
    have z : a*g 0+b*g 0*0 ≤ a*g x+b*g 0*x := h o hx hx.1
    linarith
  have last (x : ℝ) (hx : x ∈ Icc 0 a) : a*g x ≤ a*g a + b*(f x-f a) := by
    have h : MonotoneOn (fun y ↦ a*g y - b*f y) (Icc 0 a) := by
      apply rise
      intro y hy
      exact ⟨_,((m y).const_mul a).fun_sub ((d y).const_mul b),by linarith [l y hy]⟩
    have z : a*g x-b*f x ≤ a*g a-b*f a := h hx u hx.2
    linarith
  obtain ⟨x,hx,eq⟩ := reflected_mean p d
  have hy := reflect hx
  refine ⟨?_,?_,?_,?_⟩
  · linarith [first x hx,first _ hy]
  · linarith [mul_le_mul_of_nonneg_left (s o hx hx.1) p.le,
      mul_le_mul_of_nonneg_left (s o hy hy.1) p.le]
  · linarith [last x hx,last _ hy,mul_le_mul_of_nonneg_left (reflected_chord d s hx) bp]
  · linarith [mul_le_mul_of_nonneg_left (s hx u hx.2) p.le,
      mul_le_mul_of_nonneg_left (s hy u hy.2) p.le]

end
end MandelbrotArea.Periods.Doubling
