module

public import MandelbrotArea.CycleSystem
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Local inverse to the multiplier at a center

Every center of exact period n+1 has an analytic inverse branch in
a nonempty disk. The two coordinates are the parameter and the marked
periodic point, in that order.
-/

open Filter Set Metric
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- The equations determine the first derivative of any such inverse. -/
public theorem inverse_identity {n : ℕ} {a : ℂ} {g p : ℂ → ℂ}
    (hg : g 0 = a) (hp : p 0 = 0) (ga : AnalyticAt ℂ g 0) (pa : AnalyticAt ℂ p 0)
    (eq : ∀ᶠ t in 𝓝 0, cycleSystem n (g t,p t) = (0,t)) :
    centerDerivative a n * deriv g 0 = 1 := by
  have d := cycle_path hg hp ga.differentiableAt.hasDerivAt pa.differentiableAt.hasDerivAt n
  have f : (fun t ↦ cycleSystem n (g t,p t)) =ᶠ[𝓝 0] (fun t ↦ ((0:ℂ),t)) := eq
  have rhs : HasDerivAt (fun t : ℂ ↦ ((0:ℂ),t)) (0,1) 0 :=
    (hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ))
  have e := d.unique (rhs.congr_of_eventuallyEq f)
  rw [Prod.mk.injEq] at e
  rw [centerDerivative, mul_assoc, sub_eq_zero.mp e.1, e.2]

/-- A branch on the disk of multipliers of radius R. Injectivity is
a consequence of the equations, so it is not a field of this definition. -/
public structure Branch (a : ℂ) (n : ℕ) (R : ℝ) where
  g : ℂ → ℂ
  p : ℂ → ℂ
  pos : 0 < R
  le : R ≤ 1
  center : g 0 = a
  marked : p 0 = 0
  analytic : AnalyticOnNhd ℂ g (ball 0 R)
  cycle : AnalyticOnNhd ℂ p (ball 0 R)
  equation : ∀ t ∈ ball (0:ℂ) R, cycleSystem n (g t,p t) = (0,t)

public theorem Branch.derivative {a : ℂ} {n : ℕ} {R : ℝ} (b : Branch a n R) :
    centerDerivative a n * deriv b.g 0 = 1 :=
  inverse_identity b.center b.marked (b.analytic _ (mem_ball_self b.pos))
    (b.cycle _ (mem_ball_self b.pos)) (mem_of_superset (ball_mem_nhds _ b.pos) b.equation)

private lemma local_solution {a : ℂ} {n : ℕ} (h : critical n a = 0)
    (first : ∀ i < n, critical i a ≠ 0) :
    ∃ v : ℂ → ℂ × ℂ, AnalyticAt ℂ v 0 ∧ v 0 = (a,0) ∧
      ∀ᶠ t in 𝓝 0, cycleSystem n (v t) = (0,t) := by
  let L := fderiv ℂ (cycleSystem n) (a,0)
  let i := (LinearEquiv.ofBijective L.toLinearMap
    (cycleSystem_bijective h first)).toContinuousLinearEquiv
  have ha := cycleSystem_analytic n (a,0)
  have d : HasStrictFDerivAt (cycleSystem n) i.toContinuousLinearMap (a,0) :=
    ha.hasStrictFDerivAt
  let f : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) := d.toOpenPartialHomeomorph _
  have src : (a,0) ∈ f.source := d.mem_toOpenPartialHomeomorph_source
  have z : f (a,0) = (0,0) := cycleSystem_center h
  let l : ℂ → ℂ × ℂ := fun t ↦ (0,t)
  have al : AnalyticAt ℂ l 0 := analyticAt_const.prod analyticAt_id
  have inv := f.analyticAt_symm' (i := i) src ha rfl
  refine ⟨f.symm ∘ l, inv.comp_of_eq al z.symm,?_,?_⟩
  · change f.symm (0,0) = _
    rw [← z, f.left_inv src]
  · have u : f.target ∈ 𝓝 (l 0) := by
      change f.target ∈ 𝓝 ((0:ℂ),(0:ℂ))
      rw [← z]
      exact f.open_target.mem_nhds (f.map_source src)
    filter_upwards [al.continuousAt.preimage_mem_nhds u] with t ht
    exact f.right_inv ht

public theorem branch_exists {a : ℂ} {n : ℕ} (h : critical n a = 0)
    (first : ∀ i < n, critical i a ≠ 0) : ∃ R : ℝ, Nonempty (Branch a n R) := by
  obtain ⟨v,an,hv,eq⟩ := local_solution h first
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (an.eventually_analyticAt.and eq)
  let R := min r 1
  have inc : ball (0:ℂ) R ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  refine ⟨R,⟨fun z ↦ (v z).1,fun z ↦ (v z).2,lt_min hr zero_lt_one,min_le_right _ _,
    congrArg Prod.fst hv,congrArg Prod.snd hv,?_,?_,?_⟩⟩
  · exact fun t ht ↦ analyticAt_fst.comp (h (inc ht)).1
  · exact fun t ht ↦ analyticAt_snd.comp (h (inc ht)).1
  · exact fun t ht ↦ (h (inc ht)).2

end
end MandelbrotArea.Periods
