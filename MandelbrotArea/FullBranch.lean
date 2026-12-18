module

public import MandelbrotArea.MultiplierCover
public import MandelbrotArea.Coverage
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inverting the multiplier on the full unit disk

At every lifted point the inverse function theorem identifies the
continuous lift with an analytic inverse. In particular there is no
unknown radius in the estimate for any exact-period center.
-/

open Set Metric Filter Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

variable {n : ℕ}

public theorem analytic_lift {x : ℂ × ℂ} (hx : x ∈ markDomain n)
    {t₀ : ℂ} (h₀ : t₀ ∈ ball (0:ℂ) 1) (start : cycleSystem n x = (0,t₀)) :
    ∃ v : ℂ → ℂ × ℂ, AnalyticOnNhd ℂ v (ball 0 1) ∧ v t₀ = x ∧
      ∀ t ∈ ball (0:ℂ) 1, v t ∈ markDomain n ∧ cycleSystem n (v t) = (0,t) := by
  obtain ⟨v,cont,v0,eq⟩ := continuous_lift hx h₀ start
  refine ⟨v,?_,v0,eq⟩
  intro t ht
  have e := eq t ht
  have reg := (domain_regular e.1 (by rw [e.2]; exact ⟨rfl,mem_ball_zero_iff.mp ht⟩)).2
  let L := fderiv ℂ (cycleSystem n) (v t)
  let i := (LinearEquiv.ofBijective L.toLinearMap reg).toContinuousLinearEquiv
  have a := cycleSystem_analytic n (v t)
  have h : HasStrictFDerivAt (cycleSystem n) i.toContinuousLinearMap (v t) := a.hasStrictFDerivAt
  let P : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) := h.toOpenPartialHomeomorph _
  have src : v t ∈ P.source := h.mem_toOpenPartialHomeomorph_source
  have inv := P.analyticAt_symm' (i := i) src a rfl
  let l : ℂ → ℂ × ℂ := fun z ↦ (0,z)
  have al : AnalyticAt ℂ l t := analyticAt_const.prod analyticAt_id
  apply (inv.comp_of_eq al e.2.symm).congr
  have u := cont.continuousAt (isOpen_ball.mem_nhds ht)
  filter_upwards [isOpen_ball.eventually_mem ht,u.eventually (P.open_source.eventually_mem src)]
    with z hz sz
  have en : l z = P (v z) := (eq z hz).2.symm
  simp only [comp_apply,en,P.left_inv sz]

public lemma center_exact_mark {a : ℂ} (h : critical n a = 0)
    (first : ∀ i < n, critical i a ≠ 0) : ExactMark a 0 (n+1) := by
  refine ⟨(zero_start _ _).trans h,?_⟩
  rintro (_|i) hi lt
  · omega
  · rw [point,zero_start]
    exact first i (by omega)

public theorem full_branch {a : ℂ} (h : critical n a = 0)
    (first : ∀ i < n, critical i a ≠ 0) : Nonempty (Branch a n 1) := by
  have z := cycleSystem_center h
  have attr := in_target.mp (show cycleSystem n (a,0) ∈ targetDisk by
    rw [z]; exact ⟨rfl,by simp⟩)
  have d := interior_subset (domain_interior attr (center_exact_mark h first))
  obtain ⟨v,an,hv,eq⟩ := analytic_lift d (mem_ball_self one_pos) z
  exact ⟨fun t ↦ (v t).1,fun t ↦ (v t).2,one_pos,le_rfl,congrArg Prod.fst hv,
    congrArg Prod.snd hv,(fun t ht ↦ analyticAt_fst.comp (an t ht)),
    (fun t ht ↦ analyticAt_snd.comp (an t ht)),fun t ht ↦ (eq t ht).2⟩

public theorem center_geometry {U : ↑components} {a : ℂ} (ha : a ∈ U.val)
    (h : critical (period U - 1) a = 0) :
    let J := ‖centerDerivative a (period U - 1)‖
    ball a (1/(4*J)) ⊆ U.val ∧ Real.pi ≤ J^2*MeasureTheory.volume.real U.val := by
  obtain ⟨b⟩ := full_branch h (first_center ha)
  exact ⟨b.inner_disk ha,by simpa using b.area ha⟩

end
end MandelbrotArea.Periods
