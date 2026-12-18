module

public import MandelbrotArea.ParentArc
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

/-!
# The analytic contact between parent and child

Retain the one-variable transition from the child disk to the
old multiplier. It is holomorphic on the child's open disk and
across its root, and its germ intertwines the two parameter maps.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc

public structure Contact (U V : ↑components) (b : ℂ) (k : ℕ) (R : ℂ → ℂ) : Prop
    extends Repels R b k where
  periods : period V = period U*k
  primitive : IsPrimitiveRoot b k
  near : extended U ∘ R =ᶠ[𝓝 1] extended V

variable {a : ↑centers} {c p b : ℂ} {m k : ℕ} {R F : ℂ → ℂ} {U V : ↑components}

public lemma center_identity (a : ↑centers) : central (componentOf a) = a :=
  center_bijection.injective (central_spec _)

public lemma AtRoot.arc (h : Drop a c p m k) (l : AtRoot a c p F) :
    ∃ d, Arc (componentOf a) 1 d F := by
  obtain ⟨d,u,y,g,j,e⟩ := l.extend h.limit h.at_one
  refine ⟨d,norm_one,u,y,g,?_,e⟩
  rwa [Dirichlet.g,center_identity]

public theorem Drop.contact (h : Drop a c p m k) :
    ∃ U R, period U = m ∧ extended U (mulAt c p m) = c ∧
      Contact U (componentOf a) (mulAt c p m) k R := by
  obtain ⟨f,g,t,y⟩ := h.local_short
  have u : ShortPath c p m f := ⟨g,t,y⟩
  obtain ⟨U,d,per,s⟩ := h.parent u
  obtain ⟨F,R,e,r,w,_⟩ := h.repelling u
  obtain ⟨j,l⟩ := e.arc h
  refine ⟨U,R,per,(s.local_eq (mem_ball_self s.pos)).trans (congrArg Prod.fst t),
    r,?_,h.scale.1,?_⟩
  · rw [per,← h.divides,index,Nat.sub_add_cancel (period_pos _)]
  · have v : Tendsto R (𝓝 1) (𝓝 (mulAt c p m)) := r.attachment ▸ r.regular.continuousAt
    filter_upwards [v.eventually (ball_mem_nhds _ s.pos),w,ball_mem_nhds _ l.pos]
      with z hz wz kz
    exact (s.local_eq hz).trans (wz.trans (l.local_eq kz).symm)

public lemma at_circle (U : ↑components) (h : ‖b‖ ≤ 1) :
    AnalyticAt ℂ (extended U) b :=
  (Collar.spec U).analytic _ (mem_closedBall_zero_iff.mpr
    (h.trans (le_add_of_nonneg_right (Collar.spec U).pos.le)))

namespace Contact
variable (h : Contact U V b k R)
include h

public theorem root : extended U b = extended V 1 := by
  have v := h.near.eq_of_nhds
  rwa [comp_apply,h.attachment] at v

public lemma scale : deriv (extended V) 1 * (k:ℂ)^2 = -b * deriv (extended U) b := by
  have d := ((at_circle U h.unit.le).differentiableAt.hasDerivAt.comp_of_eq 1
    h.regular.differentiableAt.hasDerivAt h.attachment.symm).deriv
  rw [← h.near.deriv_eq,d,mul_assoc,h.slope,mul_comm]

public lemma speed : ‖deriv (extended V) 1‖ * (k:ℝ)^2 = ‖deriv (extended U) b‖ := by
  have e := congrArg norm h.scale
  rwa [norm_mul,norm_pow,Complex.norm_natCast,norm_mul,norm_neg,h.unit,one_mul] at e

end Contact

end NeutralCycle

end
end MandelbrotArea.Periods
