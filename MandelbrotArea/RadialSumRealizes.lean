module

public import MandelbrotArea.RadialSumVelocity
public import MandelbrotArea.NeutralBoundary
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# From a marked root to a parameter component
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

public structure Angle (w : ℂ) : Prop where
  unit : ‖w‖ = 1
  ne : w ≠ 1

public structure Realizes (p : ℕ) (w : ℂ) (x : ℂ × ℂ) (U : ↑components) : Prop where
  angle : Angle w
  index : period U = p
  exact : ExactMark x.1 x.2 p
  weight : mulAt x.1 x.2 p = w
  branch : ∃ F, ShortPath x.1 x.2 p F ∧ extended U =ᶠ[𝓝 w] proj F

variable {x y : ℂ × ℂ}

public lemma path (a : Angle w) (h : 0 < p) (u : ExactMark c z p) (v : mulAt c z p = w) :
    ∃ F, ShortPath c z p F := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have b : c ∈ neutral := by
    refine mem_iUnion.mpr ⟨n,z,(state _ _ _).1.trans u.1,?_⟩
    rw [show (orbit c z (n+1)).2 = w from v,a.unit]
  have m : IsClosed M := M_eq_multibrot ▸ isCompact_multibrot.isClosed
  have t : Orbit c z (n+1) :=
    ⟨m.frontier_subset (NeutralCycle.boundary b),h,u.1,by rw [v,a.unit]⟩
  have r := t.regular (v.trans_ne a.ne)
  have l : cycleSystem n (c,z) = (0,mulAt c z (n+1)) :=
    Prod.ext (sub_eq_zero.mpr ((state _ _ _).1.trans u.1)) rfl
  obtain ⟨F,g,d,_,q⟩ := chart (cycleSystem_analytic n _) l
    (fun x hx ↦ r.1 (hx.trans (map_zero _).symm))
  refine ⟨F,g,d,q.mono fun i e ↦ ?_⟩
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at e
  exact ⟨(state _ _ _).1.symm.trans e.1,e.2⟩

public lemma edge (a : Angle w) : w ∈ closure (ball (0:ℂ) 1) := by
  rw [closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.mpr a.unit.le

public theorem component (a : Angle w) (h : 0 < p)
    (u : ExactMark c z p) (v : mulAt c z p = w) :
    ∃ U, Realizes p w (c,z) U := by
  obtain ⟨F,f⟩ := path a h u v
  have l : Tendsto F (𝓝 w) (𝓝 (c,z)) := by rw [← v]; exact f.base ▸ f.an.continuousAt
  have g := f.an.eventually_analyticAt.and f.eq
  rw [v] at g
  obtain ⟨s,b,d⟩ := Metric.eventually_nhds_iff.mp (g.and (l.eventually (exact_nearby u)))
  let r := min s 1
  have t : 0 < r := lt_min b zero_lt_one
  have i (k) (e : k ∈ ball w r) := d ((mem_ball.mp e).trans_le (min_le_left _ _))
  obtain ⟨k,e,j⟩ := ((mem_closure_iff_frequently.mp (edge a)).and_eventually
    (ball_mem_nhds w t)).exists
  obtain ⟨⟨_,q,o⟩,n⟩ := i k j
  obtain ⟨U,P,M⟩ := exact_component (n q) (by rw [o];exact mem_ball_zero_iff.mp e)
  have an : AnalyticOnNhd ℂ (proj F) (ball w r) := fun x y ↦ analyticAt_fst.comp (i x y).1.1
  have A : Arc U w r (proj F) := by
    refine ⟨a.unit,t,min_le_right _ _,an,?_,?_⟩
    · apply (an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
        ((inverseBranch (central U)).analytic.mono inter_subset_right)
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (show k ∈ _ from ⟨j,e⟩)
      filter_upwards [isOpen_ball.eventually_mem j,isOpen_ball.eventually_mem e,
        (an k j).continuousAt.eventually ((component_open U.property).eventually_mem M)]
        with x hx kx ux
      have y := (i x hx).1.2
      exact inner_value U P ux y.1 y.2 kx
    · intro x hx
      have y := (i x hx).1.2
      refine ⟨(F x).2,?_⟩
      rw [P,cycleSystem,Nat.sub_add_cancel h]
      exact Prod.ext (sub_eq_zero.mpr ((state _ _ _).1.trans y.1)) y.2
  exact ⟨U,a,P,u,v,F,f,mem_of_superset (ball_mem_nhds _ t) (fun _ e ↦ A.local_eq e)⟩

public theorem origin (U : ↑components) (h : IsPrimitiveRoot w q) (p : 1 < q) :
    ∃ z, Realizes (period U) w (extended U w,z) U := by
  obtain ⟨c,z,F,d,y,v,r⟩ := source U h p
  have k : F w = (c,z) := by rw [← v]; exact y.base
  have t : extended U =ᶠ[𝓝 w] proj F :=
    mem_of_superset (ball_mem_nhds _ r.pos) (fun _ e ↦ r.local_eq e)
  have j := t.eq_of_nhds
  rw [proj,k] at j
  change extended U w = c at j
  rw [j]
  exact ⟨z,⟨r.unit,h.ne_one p⟩,rfl,y.exact,v,F,y.toShortPath,t⟩

namespace Realizes

public lemma pos (u : Realizes p w x U) : 0 < p := u.index ▸ period_pos U

public lemma value (u : Realizes p w x U) : extended U w = x.1 := by
  obtain ⟨F,a,b⟩ := u.branch
  rw [b.eq_of_nhds,proj,← u.weight,a.base]

public lemma slope (u : Realizes p w x U) : det x.1 x.2 p ≠ 0 ∧
    deriv (extended U) w = rate x.1 x.2 p := by
  obtain ⟨F,a,b⟩ := u.branch
  rw [b.deriv_eq,← u.weight]
  exact rate_formula u.pos (u.weight.trans_ne u.angle.ne) a

public theorem single (u : Realizes p w x U) (v : Realizes p w x V) : U = V := by
  refine (unique u.angle.unit u.angle.unit (u.value.trans v.value.symm) ?_ ?_).1
  · rw [velocity,velocity,u.index,v.index,u.slope.2,v.slope.2]
  · rw [velocity]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (period_pos _).ne'))
      (norm_pos_iff.mp (u.angle.unit.symm ▸ zero_lt_one)))
      (regular_angle U u.angle.unit u.angle.ne)

public theorem rotate (u : Realizes p w x U) (l : i < p) :
    Realizes p w (turn i x) U := by
  have y := (show IsPeriodicPt (quad x.1) p x.2 from u.exact.1)
  obtain ⟨F,a,b⟩ := u.branch
  refine ⟨u.angle,u.index,⟨y.apply_iterate i,?_⟩,
    (weight_turn u.pos u.exact.1 i).trans u.weight,
    turn i ∘ F,a.turn u.pos u.exact.1 i,b⟩
  intro j h t e
  have z : IsPeriodicPt (quad x.1) j ((quad x.1)^[i] x.2) := e
  have m := z.apply_iterate (p-i)
  rw [← iterate_add_apply, Nat.sub_add_cancel l.le, y.eq] at m
  exact u.exact.2 j h t m

end Realizes

end
end MandelbrotArea.Periods.RadialSum
