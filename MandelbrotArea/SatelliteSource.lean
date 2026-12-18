module

public import MandelbrotArea.MovingMultiplier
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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.OpenMapping

/-!
A short branch at any primitive multiplier on the unit circle

The zero of the return quotient is regular. Restriction to the
short branch computes a nonzero directional derivative, without
assuming that a component of the new period already exists.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc

public structure Source (c p : ℂ) (m k : ℕ) (f : ℂ → ℂ × ℂ) : Prop
    extends ShortPath c p m f where
  inside : c ∈ M
  positive : 0 < m
  many : 1 < k
  exact : ExactMark c p m
  primitive : IsPrimitiveRoot (mulAt c p m) k

variable {c p b : ℂ} {m k : ℕ} {f : ℂ → ℂ × ℂ}

public theorem source (U : ↑components) (h : IsPrimitiveRoot b k) (l : 1 < k) :
    ∃ c p f d, Source c p (period U) k f ∧ mulAt c p (period U) = b ∧
      Arc U b d (proj f) := by
  let a := central U
  let B := inverseBranch a
  have t := h.norm'_eq_one (zero_lt_one.trans l).ne'
  obtain ⟨⟨c,p⟩,v,s⟩ := exists_boundary B t
  have y := ((compact B).2 v).1
  obtain ⟨r,p0,q,f,w,z,j,e⟩ := extend B v s (regular y s t (h.ne_one l))
  have d : index a+1 = period U := by
    rw [index,show componentOf a = U from central_spec _,Nat.sub_add_cancel (period_pos _)]
  have u := s
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at u
  have g : mulAt c p (index a+1) = b := u.2
  have ex : ExactMark c p (index a+1) := by
    rcases split_period v ((state _ _ _).1.symm.trans u.1) with b|⟨_,_,drop⟩
    · exact b
    · exact (h.ne_one l (g.symm.trans drop.at_one)).elim
  have a0 : Arc U b r (proj f) := by
    refine ⟨t,p0,q,fun _ hz ↦ analyticAt_fst.comp (w _ hz),
      fun _ hz ↦ congrArg Prod.fst (e hz),fun z hz ↦ ⟨(f z).2,?_⟩⟩
    have vv := j z hz
    rw [index,show componentOf a = U from central_spec _] at vv
    exact vv
  refine ⟨c,p,f,r,?_,by rw [← d,g],a0⟩
  rw [← d]
  refine ⟨⟨g.symm ▸ w _ (mem_ball_self p0),by rw [g,z],?_⟩,y,Nat.succ_pos _,l,ex,g.symm ▸ h⟩
  rw [g]
  filter_upwards [ball_mem_nhds b p0] with x hx
  have a1 := j x hx
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at a1
  exact ⟨(state _ _ _).1.symm.trans a1.1,a1.2⟩

namespace Source
variable (h : Source c p m k f)
include h

public lemma root : quotient m k (c,p) = 0 :=
  (at_short h.exact.1 k).trans (h.primitive.geom_sum_eq_zero h.many)

public lemma weight_at : mulAt c p (m*k) = 1 := by
  rw [weight_pow h.exact.1,h.primitive.pow_eq_one]

public theorem regular : dc (quotient m k) (c,p) ≠ 0 ∨ dz (quotient m k) (c,p) ≠ 0 := by
  let r := mulAt c p m
  have t := (an_quotient m k (c,p)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    r h.an.differentiableAt.hasDerivAt h.base.symm
  have l := t.fun_mul ((hasDerivAt_id' r).sub_const 1)
  have eq : (fun v ↦ (quotient m k ∘ f) v * (v-1)) =ᶠ[𝓝 r] fun v ↦ v^k - 1 := by
    filter_upwards [h.eq] with v hv
    have j := at_short hv.1 k
    rw [hv.2] at j
    rw [Function.comp_apply,j,geom_sum_mul]
  have y := l.unique (((hasDerivAt_pow k r).sub_const 1).congr_of_eventuallyEq eq)
  by_contra! d
  rw [split,d.1,d.2,zero_mul,zero_mul,zero_add,zero_mul,Function.comp_apply,
    show f r = (c,p) from h.base,h.root,zero_mul,zero_add] at y
  have n := zero_lt_one.trans h.many
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr n.ne') (pow_ne_zero _
    (norm_pos_iff.mp (show 0 < ‖r‖ by rw [show ‖r‖ = 1 from h.primitive.norm'_eq_one n.ne']
                                      exact one_pos)))) y.symm

end Source

end NeutralCycle

end
end MandelbrotArea.Periods
