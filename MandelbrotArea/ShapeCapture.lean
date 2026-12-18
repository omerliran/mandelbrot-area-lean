module

public import MandelbrotArea.ShapeTransfer
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A bounded phase of every attracting orbit in the scaled region
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public lemma captured (u : x ∈ boundedReturns H) (t : x ∈ test k) :
    ∃ y, ‖phase H x y‖ ≤ 4 ∧ (quad x)^[k] y = y ∧ ‖mulAt x y k‖ < 1 := by
  obtain ⟨z,b⟩ := mem_test.mp t
  have w : ∃ i < k, ‖phase H x ((quad x)^[i] z)‖ ≤ 4 := by
    by_contra! h
    have o : IsOpen {y | 4 < ‖phase H x y‖} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id).norm
    obtain ⟨N,e⟩ := eventually_atTop.mp (b.captured o h)
    have j := Nat.le_mul_of_pos_left (N+1) (period_pos H)
    obtain ⟨q,s⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (period_pos H) (Nat.succ_pos N)).ne'
    rw [s] at j
    have a := u.2 (N+1)
    rw [sample,s,zero_start,critical_eq] at a
    exact a.not_gt (e q (Nat.le_of_succ_le_succ j))
  obtain ⟨i,_,v⟩ := w
  refine ⟨_,v,?_,?_⟩
  · rw [← iterate_add_apply,add_comm,iterate_add_apply,b.fix]
  rw [show mulAt x ((quad x)^[i] z) k = mulAt x z k from
    NeutralCycle.weight_turn (c:=x) (p:=z) b.pos b.fix i]
  obtain ⟨μ,f,d⟩ := b.derivative
  rw [mulAt,(state _ _ _).2.unique f]
  exact d

public lemma Blocks.derivative (m : Blocks H k 5 ε) (u : ‖project H x‖ ≤ 5)
    (l : ‖y‖ ≤ 4) :
    ‖deriv (scaledMap H x k) y - mulAt (project H x) y k‖ ≤ 2*ε := by
  let F := fun z ↦ scaledMap H x k z - (quad (project H x))^[k] z
  have d := m.regular _ u
  have a (z) : AnalyticAt ℂ F z :=
    (iterate_analytic H d k z).sub (iterate_entire _ _ _ (mem_univ _))
  have t : MapsTo F (ball y 1) (closedBall (F y) (2*ε)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    have b : ‖z‖ ≤ 5 := by
      have w := mem_ball.mp hz
      rw [dist_eq_norm] at w
      linarith only [w,l,norm_sub_norm_le z y]
    exact (norm_sub_le _ _).trans ((add_le_add (m.accuracy u b le_rfl)
      (m.accuracy u (l.trans (by norm_num)) le_rfl)).trans (by linarith))
  have p := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun z _ ↦ (a z).differentiableAt.differentiableWithinAt) t one_pos
  have h : HasDerivAt F (deriv (scaledMap H x k) y - mulAt (project H x) y k) y :=
    (iterate_analytic H d k y).differentiableAt.hasDerivAt.fun_sub (state _ _ _).2
  rwa [div_one,h.deriv] at p

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
