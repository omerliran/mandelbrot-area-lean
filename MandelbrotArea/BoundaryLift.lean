module

public import MandelbrotArea.NeutralRegular
public import MandelbrotArea.ArcCoverage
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

/-!
# Compactness of marked multiplier graphs and continuation

The argument works directly with the two marked cycle equations.
A regular point of the closed graph gives a local inverse agreeing
with the original lift on the full overlap by the identity theorem.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {n : ℕ} {b : ℂ} {a : ℂ} {x : ℂ × ℂ}

@[expose] public def lift (B : Branch a n 1) (t : ℂ) := (B.g t,B.p t)
@[expose] public def graph (B : Branch a n 1) := lift B '' ball (0:ℂ) 1

public theorem compact (B : Branch a n 1) :
    IsCompact (closure (graph B)) ∧ closure (graph B) ⊆ M ×ˢ closedBall (0:ℂ) 2 := by
  have h : IsCompact M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  have t := h.prod (isCompact_closedBall (0:ℂ) 2)
  have l : closure (graph B) ⊆ M ×ˢ closedBall (0:ℂ) 2 := by
    apply t.isClosed.closure_subset_iff.mpr
    rintro _ ⟨z,hz,rfl⟩
    have v := (B.multiplier hz).1
    exact ⟨v.mem,mem_closedBall_zero_iff.mpr (bounded v.mem v.pos v.fix)⟩
  exact ⟨t.of_isClosed_subset isClosed_closure l,l⟩

public theorem exists_boundary (B : Branch a n 1) (h : ‖b‖ = 1) :
    ∃ x ∈ closure (graph B), cycleSystem n x = (0,b) := by
  have co : Continuous (cycleSystem n) := continuous_iff_continuousAt.mpr
    (fun _ ↦ (cycleSystem_analytic _ _).continuousAt)
  have s := (compact B).1.image co
  have t : MapsTo (fun u : ℂ ↦ ((0:ℂ),u)) (ball (0:ℂ) 1)
      (cycleSystem n '' closure (graph B)) := by
    intro z hz
    exact ⟨lift B z,subset_closure (mem_image_of_mem _ hz),B.equation _ hz⟩
  have v := t.closure (continuous_const.prodMk continuous_id')
  rw [closure_ball _ one_ne_zero,s.isClosed.closure_eq] at v
  exact v (mem_closedBall_zero_iff.mpr h.le)

public theorem extend (B : Branch a n 1) (v : x ∈ closure (graph B))
    (s : cycleSystem n x = (0,b)) (d : Bijective (fderiv ℂ (cycleSystem n) x)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ f : ℂ → ℂ × ℂ,
      AnalyticOnNhd ℂ f (ball b r) ∧ f b = x ∧
      (∀ z ∈ ball b r, cycleSystem n (f z) = (0,z)) ∧
      EqOn f (lift B) (ball b r ∩ ball 0 1) := by
  let L := fderiv ℂ (cycleSystem n) x
  let i := (LinearEquiv.ofBijective L.toLinearMap d).toContinuousLinearEquiv
  have a := cycleSystem_analytic n x
  have g : HasStrictFDerivAt (cycleSystem n) i.toContinuousLinearMap x := a.hasStrictFDerivAt
  let P : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) := g.toOpenPartialHomeomorph _
  have y : x ∈ P.source := g.mem_toOpenPartialHomeomorph_source
  let l : ℂ → ℂ × ℂ := fun z ↦ (0,z)
  let f := P.symm ∘ l
  have e : l b = P x := s.symm
  have q : f b = x := by rw [show f b = P.symm (l b) from rfl,e,P.left_inv y]
  have la : AnalyticAt ℂ l b := analyticAt_const.prod analyticAt_id
  have k : AnalyticAt ℂ f b := (P.analyticAt_symm' (i := i) y a rfl).comp_of_eq la e
  have h : ∀ᶠ z in 𝓝 b, cycleSystem n (f z) = (0,z) := by
    have u : l b ∈ P.target := e ▸ P.map_source y
    filter_upwards [la.continuousAt.eventually (P.open_target.eventually_mem u)] with z hz
    exact P.right_inv hz
  obtain ⟨m,m0,sub⟩ := Metric.eventually_nhds_iff.mp (k.eventually_analyticAt.and h)
  let r := min m 1
  have p : 0 < r := lt_min m0 zero_lt_one
  have a1 : AnalyticOnNhd ℂ f (ball b r) :=
    fun _ hz ↦ (sub ((mem_ball.mp hz).trans_le (min_le_left _ _))).1
  refine ⟨r,p,min_le_right _ _,f,a1,q,fun _ hz ↦
    (sub ((mem_ball.mp hz).trans_le (min_le_left _ _))).2,?_⟩
  have z : ContinuousAt (fun t ↦ (cycleSystem n t).2) x := a.continuousAt.snd
  have u := z.eventually (show ball b r ∈ 𝓝 ((cycleSystem n x).2) by rw [s]; exact ball_mem_nhds _ p)
  obtain ⟨_,⟨t,ht,rfl⟩,ys,tv⟩ := ((mem_closure_iff_frequently.mp v).and_eventually
    ((P.open_source.eventually_mem y).and u)).exists
  have e₀ (t : ℂ) (ht : t ∈ ball (0:ℂ) 1) : P (lift B t) = l t := B.equation _ ht
  have t0 : t ∈ ball b r := by
    change (P (lift B t)).2 ∈ ball b r at tv
    rw [e₀ t ht] at tv
    exact tv
  have a2 : AnalyticOnNhd ℂ (lift B) (ball 0 1) := fun _ hz ↦
    (B.analytic _ hz).prod (B.cycle _ hz)
  apply (a1.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (a2.mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    (show t ∈ _ from ⟨t0,ht⟩)
  filter_upwards [isOpen_ball.eventually_mem ht,
    (a2 _ ht).continuousAt.eventually (P.open_source.eventually_mem ys)] with i hi w
  change P.symm (l i) = _
  rw [← e₀ i hi,P.left_inv w]

public theorem angle (U : ↑components) (h : ‖b‖ = 1) (l : b ≠ 1) :
    ∃ d : ℝ, ∃ F : ℂ → ℂ, Arc U b d F := by
  let B := inverseBranch (central U)
  obtain ⟨x,v,s⟩ := exists_boundary B h
  have a := ((compact B).2 v).1
  obtain ⟨r,p,t,f,w,_,k,e⟩ := extend B v s (regular a s h l)
  refine ⟨r,fun z ↦ (f z).1,h,p,t,fun _ hz ↦ analyticAt_fst.comp (w _ hz),
    fun _ hz ↦ congrArg Prod.fst (e hz),fun z hz ↦ ⟨(f z).2,?_⟩⟩
  have v := k z hz
  rw [index,central_spec] at v
  exact v

end NeutralCycle

end
end MandelbrotArea.Periods
