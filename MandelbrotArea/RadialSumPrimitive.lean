module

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
/-!
# Roots of nonzero speed have an incoming satellite relation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

public lemma full_zero {P : ℂ → ℂ × ℂ}
    (an : AnalyticAt ℂ P 1) (v : P 1 = (c,z))
    (e : ∀ᶠ t in 𝓝 1, cycleSystem n (P t) = (0,t))
    (o : Orbit c z (n+1)) (h : ExactMark c z (n+1)) :
    deriv (proj P) 1 = 0 := by
  have t := (cycleSystem_analytic n (c,z)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 1
    an.differentiableAt.hasDerivAt v.symm
  have y := t.unique (((hasDerivAt_const (1:ℂ) (0:ℂ)).prodMk
    (hasDerivAt_id' 1)).congr_of_eventuallyEq e)
  have d := e.self_of_nhds
  rw [v] at d
  have l : mulAt c z (n+1) = 1 := congrArg Prod.snd d
  have m := (hasFDerivAt_fst (𝕜:=ℂ) (p:=P 1)).comp_hasDerivAt 1 an.differentiableAt.hasDerivAt
  have k : deriv (proj P) 1 = (deriv P 1).1 := m.deriv
  rw [k]
  have q := congrArg Prod.fst y
  rw [tangent_eq] at q
  dsimp only at q
  have p := o.first (deriv P 1).1 (deriv P 1).2 (n+1) le_rfl
  rw [sub_eq_zero] at q
  rw [q,l,div_one] at p
  exact (mul_eq_zero.mp (add_eq_left.mp p.symm)).resolve_left (o.sum_ne l h.2)

public theorem incoming (V : ↑components) (p : deriv (extended V) 1 ≠ 0) :
    ∃ U w k R, Contact U V w k R := by
  let A := central V
  let B := inverseBranch A
  obtain ⟨⟨c,z⟩,v,s⟩ := exists_boundary B (norm_one (α:=ℂ))
  have e := s
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at e
  have f : point c z (index A+1) = z := (state _ _ _).1.symm.trans e.1
  have l : mulAt c z (index A+1) = 1 := e.2
  rcases split_period v f with h|⟨m,k,d⟩
  · have o : Orbit c z (index A+1) :=
      ⟨((compact B).2 v).1,Nat.succ_pos _,f,by rw [l,norm_one]⟩
    obtain ⟨r,pos,q,g,j,u,y,b⟩ := NeutralCycle.extend B v s (o.parabolic_regular l h.2)
    have hA : Arc V 1 r (proj g) := by
      refine ⟨norm_one,pos,q,fun _ hz ↦ analyticAt_fst.comp (j _ hz),
        fun _ hz ↦ congrArg Prod.fst (b hz),fun w hz ↦ ⟨(g w).2,?_⟩⟩
      rw [← show index A = period V-1 by rw [index,show componentOf A = V from central_spec _]]
      exact y w hz
    have a : extended V =ᶠ[𝓝 1] proj g :=
      mem_of_superset (ball_mem_nhds _ pos) (fun _ i ↦ hA.local_eq i)
    exact False.elim (p (a.deriv_eq.trans (full_zero (j _ (mem_ball_self pos)) u
      (mem_of_superset (ball_mem_nhds _ pos) y) o h)))
  · obtain ⟨U,R,_,_,t⟩ := d.contact
    rw [show componentOf A = V from central_spec _] at t
    exact ⟨U,_,k,R,t⟩

end
end MandelbrotArea.Periods.RadialSum
