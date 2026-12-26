module

public import MandelbrotArea.SheetLift
public import MandelbrotArea.EveryAngle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extended inverse multipliers, including the root and the converse
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Sheets
noncomputable section

open NeutralCycle
variable {U : ↑components} {c a z t w v u : ℂ} {R S r d D ε δ : ℝ} {n p q m k j : ℕ}
  {V W : Set ℂ} {f g F G : ℂ → ℂ}

/-- A marked sector which visits the given component must agree with its
multiplier inverse throughout the inner lens. -/
public lemma identify (s : Patch R V) (an : AnalyticOnNhd ℂ F V)
    (per : period U = m) (x : t ∈ V ∩ ball (0:ℂ) 1) (mem : F t ∈ U.val)
    (sol : ∀ w ∈ V, ∃ a, ExactMark (F w) a m ∧ mulAt (F w) a m = w) :
    EqOn F (Dirichlet.g U) (V ∩ ball 0 1) := by
  have bn : AnalyticOnNhd ℂ (Dirichlet.g U) (ball 0 1) := (inverseBranch (central U)).analytic
  refine (an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (bn.mono inter_subset_right) (s.cv.inter (convex_ball 0 1)).isPreconnected x ?_
  filter_upwards [s.op.mem_nhds x.1,isOpen_ball.mem_nhds x.2,
    (an t x.1).continuousAt.eventually ((component_open U.property).eventually_mem mem)]
    with w u v a
  obtain ⟨z,ex,mu⟩ := sol w u
  exact inner_value U per a ex.1 mu v

public theorem sector (h : Regular R) (two : R ≤ 2) (s : Patch R V) (U : ↑components) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧ EqOn F (Dirichlet.g U) (V ∩ ball 0 1) ∧
      ∀ w ∈ V, ∃ a, ExactMark (F w) a (period U) ∧ mulAt (F w) a (period U) = w := by
  obtain ⟨t,x,_⟩ := s.inside zero_lt_one
  let B := inverseBranch (central U)
  have e : ExactMark (B.g t) (B.p t) (index (central U)+1) :=
    graph_exact (central U) (x := (B.g t,B.p t)) ⟨t,x.2,rfl⟩
  obtain ⟨F,an,init,sol⟩ := sector_lift h two s x.1 e (B.multiplier x.2).2
  have mem : F t ∈ U.val := by
    rw [init,← Dirichlet.image]
    exact mem_image_of_mem _ x.2
  have per : index (central U) + 1 = period U := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos _)]
  rw [per] at sol
  exact ⟨F,an,identify s an rfl x mem sol,sol⟩

/-- A uniform annulus of regular repelling markings gives an extension
of every inverse multiplier. Only parameter projections are glued. -/
public theorem extend (h : Regular R) (one : 1 < R) (two : R ≤ 2) (U : ↑components) :
    ∃ F, Sheet U R F := by
  obtain ⟨r,G,arc⟩ := root_angle U
  obtain ⟨F,an,root,patch⟩ := patch_glue one arc.pos arc.analytic (by
    intro V s
    obtain ⟨f,a,b,_⟩ := sector h two s U
    exact ⟨f,a,s.agree a arc.analytic arc.pos b arc.agrees⟩)
  have at_point (w : ℂ) (u : w ∈ ball (0:ℂ) R) (ne : w ≠ 1) :
      (w ∈ ball (0:ℂ) 1 → F w = Dirichlet.g U w) ∧
      ∃ z, ExactMark (F w) z (period U) ∧ mulAt (F w) z (period U) = w := by
    obtain ⟨V,s,v⟩ := patch_at one u ne
    obtain ⟨f,a,b,sol⟩ := sector h two s U
    rw [patch s a (s.agree a arc.analytic arc.pos b arc.agrees) v]
    exact ⟨fun k ↦ b ⟨v,k⟩,sol w v⟩
  refine ⟨F,one,an,?_,?_⟩
  · intro w v
    have ne : w ≠ 1 := by
      intro e
      have m := mem_ball_zero_iff.mp v
      rw [e,norm_one] at m
      exact (lt_irrefl _ m)
    exact (at_point w (ball_subset_ball one.le v) ne).1 v
  · intro w u
    by_cases ne : w = 1
    · subst w
      obtain ⟨z,e⟩ := arc.equation 1 (mem_ball_self arc.pos)
      rw [root (mem_ball_self arc.pos)]
      have k := solves_iff.mp e
      rw [Nat.sub_add_cancel (period_pos _)] at k
      exact ⟨z,k.1,k.2,fun h ↦ (h rfl).elim⟩
    obtain ⟨z,x,y⟩ := (at_point w u ne).2
    exact ⟨z,x.1,y,fun _ ↦ x⟩

/-- Conversely, every exact marking in the punctured disk belongs to the
extension from a component of the same period. -/
public theorem represents (h : Regular R) (one : 1 < R) (two : R ≤ 2)
    (ex : ExactMark c z (n+1)) (v : mulAt c z (n+1) = t) (ne : t ≠ 1) (b : ‖t‖ < R) :
    ∃ U : ↑components, period U = n+1 ∧ ∀ F, Sheet U R F → F t = c := by
  obtain ⟨V,s,u⟩ := patch_at one (mem_ball_zero_iff.mpr b) ne
  obtain ⟨f,a,e,sol⟩ := sector_lift h two s u ex v
  obtain ⟨w,x,_⟩ := s.inside zero_lt_one
  obtain ⟨y,mark,mu⟩ := sol w x.1
  obtain ⟨U,per,mem⟩ := exact_component mark (by rw [mu]; exact mem_ball_zero_iff.mp x.2)
  have agree := identify s a per x mem sol
  refine ⟨U,per,?_⟩
  intro F sheet
  have eq : EqOn F f V := by
    refine (sheet.analytic.mono s.sub).eqOn_of_preconnected_of_eventuallyEq
      a s.cv.isPreconnected x.1 ?_
    filter_upwards [s.op.mem_nhds x.1,isOpen_ball.mem_nhds x.2] with y m n
    exact (sheet.agrees n).trans (agree ⟨m,n⟩).symm
  exact (eq u).trans e

end
end MandelbrotArea.Periods.Sheets
