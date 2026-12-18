module

public import MandelbrotArea.RealCurvature
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Restricting curvature tests to the last increasing interval

A positive slope at the right endpoint forces a nonempty final
interval of increase. A uniform bound on normalized curvature
there precludes any preceding zero of the slope.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.RealBounds
noncomputable section

open ReturnJet
variable {c a t k : ℝ} {q : ℕ}

private lemma rising {g : ℝ → ℝ} (d : ∀ x, DifferentiableAt ℝ g x)
    (p : 0 < g a)
    (b : ∀ t ∈ Ioo c a, (∀ x ∈ Ioo t a, 0 < g x) → 0 < g t → deriv g t ≤ k*(g t)^2)
    (f : ℝ → ℝ) (h : ∀ x, HasDerivAt f (g x) x) :
    ∀ t ∈ Ioo c a, 0 < g t := by
  have cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (d t).continuousAt
  intro t ht
  by_contra! e
  let S := Icc t a ∩ {y | g y ≤ 0}
  have cs : IsCompact S := isCompact_Icc.inter_right (isClosed_le cont continuous_const)
  obtain ⟨z,hz,m⟩ := cs.exists_isMaxOn ⟨t,left_mem_Icc.mpr ht.2.le,e⟩ continuousOn_id
  have l : z < a := hz.1.2.lt_of_ne (fun eq ↦
    p.not_ge (eq ▸ (show g z ≤ 0 from hz.2)))
  have r (x : ℝ) (hx : x ∈ Ioo z a) : 0 < g x := by
    by_contra! s
    exact hx.1.not_ge (m ⟨⟨hz.1.1.trans hx.1.le,hx.2.le⟩,s⟩)
  let F := fun x ↦ Real.exp (-(k*f x))
  have y (x : ℝ) : HasDerivAt F (F x * -(k*g x)) x := ((h x).const_mul k).neg.exp
  have o : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (y x).continuousAt
  have w : F a * g a ≤ F z * g z := by
    refine high_decline (g := fun x ↦ F x * g x) (o.mul cont)
      (mul_pos (Real.exp_pos _) p) (c := z) ?_ (left_mem_Icc.mpr l.le)
    intro x hx _
    have u := b x ⟨((ht.1.trans_le hz.1.1).trans hx.1),hx.2⟩
      (fun j hj ↦ r j ⟨hx.1.trans hj.1,hj.2⟩) (r _ hx)
    exact ⟨_,(y x).mul (d x).hasDerivAt,by
      linarith [mul_le_mul_of_nonneg_left u (show 0 ≤ F x from (Real.exp_pos _).le)]⟩
  exact (mul_pos (show 0 < F a from Real.exp_pos _) p).not_ge
    (w.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hz.2))

@[expose] public def Terminal (q : ℕ) (a t : ℝ) :=
  ∀ x ∈ Ioo t a, 0 < deriv (height q) x

public theorem terminal_curvature (h : Hit a q)
    (b : ∀ t ∈ Ioo c a, Terminal q a t → Curvature k q t) :
    ∀ t ∈ Ioo c a, Curvature k q t := by
  have p : 0 < deriv (height q) a := h.slope.deriv.symm ▸ h.positive
  have d (x : ℝ) := (analytic_height q x).deriv.differentiableAt
  have g := rising d p b (height q)
    (fun x ↦ (analytic_height q x).differentiableAt.hasDerivAt)
  exact fun t ht ↦ b t ht fun x hx ↦ g x ⟨ht.1.trans hx.1,hx.2⟩

public lemma Hit.height_away (h : Hit a q) (l : t < a) (w : Terminal q a t)
    (p : 1/64 ≤ (a-t) * deriv (height q) a) : height q t ≤ -(1/128) := by
  let D := deriv (height q) a
  have d : 0 < D := by rw [show D = _ from h.slope.deriv]; exact h.positive
  let z := a - (1/64)/D
  have j : z < a := sub_lt_self _ (by positivity)
  have s : t ≤ z := by
    exact (le_sub_comm).mpr ((div_le_iff₀ d).mpr p)
  have m : MonotoneOn (height q) (Icc t a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ ↦ (analytic_height _ _).continuousAt.continuousWithinAt)
      (fun x _ ↦ (analytic_height _ _).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    exact fun x hx ↦ (w x hx).le
  have u := m (left_mem_Icc.mpr l.le) ⟨s,j.le⟩ s
  obtain ⟨x,hx,y⟩ := exists_hasDerivAt_eq_slope (height q) (deriv (height q)) j
    (fun x _ ↦ (analytic_height _ _).continuousAt.continuousWithinAt)
    (fun x _ ↦ (analytic_height _ _).differentiableAt.hasDerivAt)
  have r : (a-z)*D = 1/64 := by
    unfold z
    field_simp
    ring
  have e := (h.local_bounds (t := x) (by
    rw [abs_of_neg (sub_neg.mpr hx.2)]
    change _ * D ≤ _
    linarith [mul_lt_mul_of_pos_right hx.1 d])).1
  rw [h.height_zero,eq_div_iff (sub_ne_zero.mpr j.ne')] at y
  change D/2 ≤ _ at e
  linarith [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr j.le)]

end
end MandelbrotArea.Periods.Renorm.RealBounds
