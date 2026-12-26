module

public import MandelbrotArea.Density
import MandelbrotArea.LittleFilled
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.NormNum

/-!
# Inverse continuation away from finitely many critical values

A prescribed lift continues over an interval or an open ball by successive
square roots. Agreement at any point determines the lift on a connected
set. The lift of the identity on a ball is analytic at every point.
-/

open Set Function Filter Metric
open scoped Topology Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c x y z : ℂ} {m : ℕ} {s r : ℝ}

/-- The forbidden values of the iterate lie among the first m critical values. -/
public lemma lift_regular (avoid : ∀ i < m, critical i c ≠ (quad c)^[m] x) :
    deriv ((quad c)^[m]) x ≠ 0 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have nz : x ≠ 0 := by
      intro e
      exact avoid m (Nat.lt_succ_self _) (by rw [critical_eq,iterate_succ_apply,e]; simp [quad])
    have n := ih (x := quad c x) (fun i hi ↦ avoid i (Nat.lt_succ_of_lt hi))
    have a := Renorm.iterate_entire c m (quad c x) (mem_univ _)
    rw [iterate_succ,(a.differentiableAt.hasDerivAt.comp x (quad_deriv c x)).deriv]
    exact mul_ne_zero n (mul_ne_zero two_ne_zero nz)

section
variable {T : Type*} [TopologicalSpace T] {U : Set T} {t : T} {γ f g : T → ℂ}

/-- Agreement at one parameter determines both continuous lifts on the whole set. -/
public theorem lift_unique (conn : IsPreconnected U)
    (avoid : ∀ i < m, critical i c ∉ γ '' U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (F : ∀ u ∈ U, (quad c)^[m] (f u) = γ u)
    (G : ∀ u ∈ U, (quad c)^[m] (g u) = γ u)
    (ht : t ∈ U) (e : f t = g t) : EqOn f g U := by
  intro v hv
  refine conn.induction₂' (fun a b ↦ f a = g a → f b = g b) ?_
    (fun _ _ _ _ _ _ h k ↦ k ∘ h) ht hv e
  intro u hu
  by_cases eq : f u = g u
  · have nz : deriv ((quad c)^[m]) (f u) ≠ 0 := lift_regular fun i hi he ↦
      avoid i hi ⟨u,hu,(F u hu).symm.trans he.symm⟩
    have inv := (Renorm.iterate_entire c m (f u) (mem_univ _)).hasStrictDerivAt.eventually_left_inverse nz
    have d : Tendsto g (𝓝[U] u) (𝓝 (f u)) := by rw [eq]; exact hg u hu
    filter_upwards [self_mem_nhdsWithin,(hf u hu).eventually inv,d.eventually inv] with w hw a b
    rw [F w hw] at a
    rw [G w hw] at b
    exact ⟨fun _ ↦ a.symm.trans b,fun _ ↦ eq⟩
  · filter_upwards [((hf u hu).sub (hg u hu)).eventually_ne (sub_ne_zero.mpr eq)] with w hw
    exact ⟨fun h ↦ (eq h).elim,fun h ↦ (sub_ne_zero.mp hw h).elim⟩

private lemma lift_on [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (a : ContinuousOn γ U) (avoid : ∀ i < m, critical i c ∉ γ '' U)
    (ht : t ∈ U) (e : (quad c)^[m] x = γ t) :
    ∃ f : T → ℂ, ContinuousOn f U ∧ f t = x ∧ ∀ u ∈ U, (quad c)^[m] (f u) = γ u := by
  induction m generalizing x with
  | zero => exact ⟨γ,a,e.symm,fun _ _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨l,b,base,eq⟩ := ih (x := quad c x) (fun i hi ↦ avoid i (Nat.lt_succ_of_lt hi)) e
    let P : C(U,ℂ) := ⟨fun u ↦ l u - c,
      (continuousOn_iff_continuous_domRestrict.mp b).sub continuous_const⟩
    have start : x^2 = P ⟨t,ht⟩ := by
      change x^2 = l t - c
      rw [base,quad,add_sub_cancel_right]
    have nz (u : U) : P u ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have h := eq u u.property
      rw [show l u = c from he,← critical_eq] at h
      exact avoid m (Nat.lt_succ_self _) ⟨u,u.property,h.symm⟩
    obtain ⟨L,⟨init,solves⟩,_⟩ := (isCoveringMapOn_npow 2 (𝕜 := ℂ) (by norm_num)
      ).existsUnique_continuousMap_lifts P (a₀ := ⟨t,ht⟩) (e₀ := x) start nz
    let f (u : T) := if h : u ∈ U then L ⟨u,h⟩ else x
    have val (u) (hu : u ∈ U) : f u = L ⟨u,hu⟩ := by simp [f,hu]
    refine ⟨f,?_,(val t ht).trans init,fun u hu ↦ ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact L.continuous.congr fun u ↦ (val u u.property).symm
    have sq : L ⟨u,hu⟩ ^ 2 = l u - c := congrFun solves ⟨u,hu⟩
    rw [iterate_succ_apply,val u hu,quad,sq,sub_add_cancel,eq u hu]

end

variable {γ f g : ℝ → ℂ}
local notation "I" => Icc (0:ℝ) 1

/-- Lift a path through a prescribed preimage of its initial point. -/
public theorem interval_lift (g : ContinuousOn γ I)
    (avoid : ∀ i < m, critical i c ∉ γ '' I) (e : (quad c)^[m] x = γ 0) :
    ∃ f : ℝ → ℂ, ContinuousOn f I ∧ f 0 = x ∧ ∀ s ∈ I, (quad c)^[m] (f s) = γ s := by
  have h : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  let _ : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,h⟩
  let _ : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  exact lift_on g avoid h e

/-- Uniqueness applies in both directions along the interval. -/
public theorem interval_unique (avoid : ∀ i < m, critical i c ∉ γ '' I)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (F : ∀ t ∈ I, (quad c)^[m] (f t) = γ t)
    (G : ∀ t ∈ I, (quad c)^[m] (g t) = γ t)
    (hs : s ∈ I) (e : f s = g s) : EqOn f g I :=
  lift_unique isPreconnected_Icc avoid hf hg F G hs e

/-- The prescribed value of the inverse can be at any point of the ball. -/
public theorem ball_lift (avoid : ∀ i < m, critical i c ∉ ball z r)
    (hy : y ∈ ball z r) (e : (quad c)^[m] x = y) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball z r) ∧ f y = x ∧
      ∀ w ∈ ball z r, (quad c)^[m] (f w) = w := by
  let _ : ContractibleSpace (ball z r) := (convex_ball z r).contractibleSpace ⟨y,hy⟩
  let _ : LocallyPathConnectedSpace (ball z r) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨f,d,base,eq⟩ := lift_on (γ := id) (m := m) (c := c) continuousOn_id
    (by simpa only [image_id] using avoid) hy e
  refine ⟨f,?_,base,eq⟩
  intro u hu
  have nz : deriv ((quad c)^[m]) (f u) ≠ 0 := lift_regular fun i hi he ↦
    avoid i hi ((he.trans (eq u hu)).symm ▸ hu)
  have a := Renorm.iterate_entire c m (f u) (mem_univ _)
  have b := a.analyticAt_localInverse nz
  rw [eq u hu] at b
  apply b.congr
  filter_upwards [isOpen_ball.eventually_mem hu,
    (d.continuousAt (isOpen_ball.mem_nhds hu)).eventually
      (a.hasStrictDerivAt.eventually_left_inverse nz)] with w hw l
  rw [eq w hw] at l
  exact l

end
end MandelbrotArea.Periods.Stationary
