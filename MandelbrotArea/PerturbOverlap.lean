module

public import MandelbrotArea.PerturbSheet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two continued components are either identical or disjoint at every deformation
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

namespace Sheet

variable (b : Sheet T k)

@[expose] public def region (e : ℂ) := b.g e '' ball 0 1

public lemma slice (l : ‖e‖ < 1) : AnalyticOnNhd ℂ (b.g e) (ball 0 1) := by
  intro w hw
  have p : (e,w) ∈ bidisk := in_bidisk.mpr ⟨l,mem_ball_zero_iff.mp hw⟩
  exact (b.analytic _ p).comp_of_eq
    (show AnalyticAt ℂ (fun w ↦ (e,w)) w from analyticAt_const.prod analyticAt_id) rfl

public lemma inj (l : ‖e‖ < 1) : InjOn (b.g e) (ball 0 1) := by
  intro v hv w hw eq
  have p := mem_ball_zero_iff.mp hv
  have q := mem_ball_zero_iff.mp hw
  have y := b.inside l p
  have t := b.weight l p
  rw [eq] at y t
  exact t.symm.trans ((y.same (b.inside l q)).2.2.symm.trans (b.weight l q))

@[expose] public def lifted (i : ℕ) (z : ℂ × ℂ) :=
  (z.1,b.g z.1 z.2,orbitAt T i (z.1,b.g z.1 z.2,b.mark z.1 z.2))

public lemma sol (i : ℕ) {z : ℂ × ℂ} (hz : z ∈ bidisk) :
    b.lifted i z ∈ exactSet T k ∧ system T k (b.lifted i z) = line z := by
  obtain ⟨p,q⟩ := in_bidisk.mp hz
  have h := b.inside p q
  exact ⟨⟨p,h.rotate i⟩,Prod.ext rfl
    (Prod.ext (sub_eq_zero.mpr (h.rotate i).fixed) ((h.weight i).trans (b.weight p q)))⟩

public lemma move (d : Deformation T) (i : ℕ) {z : ℂ × ℂ} (hz : z ∈ bidisk) :
    AnalyticAt ℂ (b.lifted i) z := by
  have a : AnalyticAt ℂ (b.lifted 0) z :=
    analyticAt_fst.prod ((b.analytic _ hz).prod (b.periodic _ hz))
  have t := (b.sol 0 hz).1
  have y : Stays T i (b.lifted 0 z) := ⟨t.1.le,t.2.param,fun j _ ↦ t.2.bound j⟩
  exact analyticAt_fst.prod ((b.analytic _ hz).prod
    ((d.iterate y (Nat.le_succ i)).comp_of_eq a rfl))

public lemma agree (d : Deformation T) (r : Sheet T k) (l : ‖e‖ < 1)
    (m : ‖w‖ < 1) (eq : b.g e w = r.g e w) :
    EqOn (uncurry b.g) (uncurry r.g) bidisk := by
  have t := b.inside l m
  rw [eq] at t
  obtain ⟨i,j⟩ := (t.same (r.inside l m)).2.1
  have z : (e,w) ∈ bidisk := in_bidisk.mpr ⟨l,m⟩
  have k' : b.lifted i (e,w) = r.lifted 0 (e,w) := by
    simp only [lifted,orbitAt,iterate_zero_apply,eq,j]
  have h := (b.sol i z).1
  obtain ⟨V,a,u⟩ := local_injective (d.analytic_system (solves h).1) (d.regular h)
  have v := (b.move d i z).continuousAt
  have y := (r.move d 0 z).continuousAt
  apply b.analytic.eqOn_of_preconnected_of_eventuallyEq r.analytic
    (convex_ball _ _).isPreconnected z
  filter_upwards [isOpen_ball.eventually_mem z,v.eventually (eventually_mem_set.mpr a),
    y.eventually (eventually_mem_set.mpr (k' ▸ a))] with t ht f g
  exact congrArg (fun x ↦ x.2.1) (u f g ((b.sol i ht).2.trans (r.sol 0 ht).2.symm))

public lemma overlap (d : Deformation T) (r : Sheet T n) (l : ‖e‖ < 1)
    (x' : x ∈ b.region e) (y' : x ∈ r.region e) :
    n = k ∧ ∀ v : ℂ, ‖v‖ < 1 → b.region v = r.region v := by
  obtain ⟨w,hw,rfl⟩ := x'
  obtain ⟨u,hu,eq⟩ := y'
  have p := mem_ball_zero_iff.mp hw
  have q := mem_ball_zero_iff.mp hu
  have a := r.inside l q
  have j := r.weight l q
  rw [eq] at a j
  obtain ⟨nk,_,m⟩ := (b.inside l p).same a
  have t := j.symm.trans (m.trans (b.weight l p))
  subst n u
  refine ⟨rfl,fun v hv ↦ image_congr fun w hw ↦ ?_⟩
  exact b.agree d r l p eq.symm (x:=(v,w)) (in_bidisk.mpr ⟨hv,mem_ball_zero_iff.mp hw⟩)

end Sheet

end
end MandelbrotArea.Periods.Perturbation
