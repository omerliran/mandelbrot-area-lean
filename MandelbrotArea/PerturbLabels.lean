module

public import MandelbrotArea.PerturbOverlap
public import MandelbrotArea.ParentArc
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
# Identifying the initial components by their inverse multiplier maps
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

@[expose] public def quadratic (F : ℂ × ℂ → ℂ) := ∀ s, act F s = quad s

public lemma quadratic.mult_eq (h : quadratic F) (a x : ℂ) (k : ℕ) :
    mult F k a x = mulAt a x k := by
  rw [mult,h a]
  exact (state _ _ _).2.deriv

public lemma quadratic.mark (h : quadratic F) (v : Inside F k a x) :
    ExactMark a x k ∧ ‖mulAt a x k‖ < 1 := by
  refine ⟨⟨?_,?_⟩,by rw [← h.mult_eq];exact v.attracting⟩
  · rw [point,← h a];exact v.fixed
  · intro i d l
    unfold point
    rw [← h a];exact v.early i ⟨d,l⟩

public lemma quadratic.through (h : quadratic F) (v : Small F) (m : a ∈ layer k) :
    ∃ x, Inside F k a x := by
  obtain ⟨x,t⟩ := mem_test.mp m.1
  have u := critical_bound t.mem 0
  change ‖a‖ ≤ 2 at u
  refine ⟨x,⟨v,u.trans (by norm_num),?_⟩,t.pos,?_,?_⟩
  · intro i
    have b : IsPeriodicPt (quad a) k x := t.fix
    rw [h a,← b.iterate_mod_apply i]
    obtain ⟨r,o,j⟩ := cycle_separated t _ (Nat.mod_lt i t.pos)
    by_contra! d
    have e := j _ ⟨0,show 3 ≤ ‖(quad a)^[i%k] x‖ from by linarith⟩
    exact o.not_ge (by simpa using e)
  · rw [h a];exact layer_minimal m t
  · rw [h.mult_eq];exact mulAt_small t

public lemma Sheet.initial (b : Sheet T k) (h : quadratic (T 0))
    (p : period U = k) (m : x ∈ U.val) (l : x ∈ b.region 0) :
    b.region 0 = U.val := by
  obtain ⟨w,hw,rfl⟩ := l
  have z : ‖(0:ℂ)‖ < 1 := by norm_num
  have a := b.slice z
  have q : AnalyticOnNhd ℂ (Dirichlet.g U) (ball 0 1) := (inverseBranch (central U)).analytic
  have j : EqOn (b.g 0) (Dirichlet.g U) (ball 0 1) := by
    apply a.eqOn_of_preconnected_of_eventuallyEq q (convex_ball _ _).isPreconnected hw
    filter_upwards [isOpen_ball.eventually_mem hw,(a _ hw).continuousAt.eventually
      ((component_open U.property).eventually_mem m)] with t ht v
    have y := mem_ball_zero_iff.mp ht
    have u := h.mark (b.inside z y)
    exact NeutralCycle.inner_value U p v u.1.1
      ((h.mult_eq _ _ _).symm.trans (b.weight z y)) ht
  exact (image_congr j).trans (Dirichlet.image U)

public structure Atlas (T : ℂ → ℂ × ℂ → ℂ) where
  deformation : Deformation T
  initial : quadratic (T 0)
  label : ∀ U : ↑components, Sheet T (period U)
  source : ∀ U : ↑components, (label U).region 0 = U.val

public theorem Deformation.atlas (d : Deformation T) (h : quadratic (T 0)) :
    Nonempty (Atlas T) := by
  have l (U : ↑components) :
      ∃ b : Sheet T (period U), b.region 0 = U.val := by
    obtain ⟨a,ha⟩ := component_nonempty U.property
    obtain ⟨x,v⟩ := h.through (d.small _ (by norm_num)) (period_spec U ha)
    obtain ⟨b,e,_⟩ := d.sheet (by norm_num : ‖(0:ℂ)‖ < 1) v
    exact ⟨b,b.initial h rfl ha ⟨_,mem_ball_zero_iff.mpr v.attracting,e⟩⟩
  choose b e using l
  exact ⟨⟨d,h,b,e⟩⟩

end
end MandelbrotArea.Periods.Perturbation
