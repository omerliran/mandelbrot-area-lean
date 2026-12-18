module

public import MandelbrotArea.ShapeCycle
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
A uniform cardioid approximation for an isolated component

The error estimate is uniform in the multiplier on the open unit disk.
The proof uses a first exit argument inside that disk.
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

namespace Model
variable (hyp : Model H 5 ε) (lim : ε ≤ 1/8)
include hyp lim

public lemma internal (t : w ∈ ball (0:ℂ) 1) : ‖base H w‖ < 5 ∧ ‖mark H w‖ < 1 := by
  let V := fun z ↦ max (‖base H z‖/5) ‖mark H z‖
  have c : ContinuousOn V (ball 0 1) :=
    ((base_analytic H).continuousOn.norm.div_const _).sup (mark_analytic H).continuousOn.norm
  suffices V w < 1 by
    have s := max_lt_iff.mp this
    exact ⟨by linarith only [s.1],s.2⟩
  by_contra! k
  have z : V 0 = 0 := by simp [V,base_zero,mark_zero]
  obtain ⟨x,hx,e⟩ := (convex_ball (0:ℂ) 1).isPreconnected.intermediate_value
    (mem_ball_self one_pos) t c (show 1 ∈ Icc (V 0) (V w) from ⟨by rw [z]; norm_num,k⟩)
  have d := max_le_iff.mp e.le
  have a := hyp.better lim hx (by linarith only [d.1]) d.2
  exact e.not_lt (max_lt (by linarith only [a.1] : ‖base H x‖/5 < 1) a.2)

public theorem cardioid (t : w ∈ ball (0:ℂ) 1) :
    ‖base H w - 2*Interior.parameter w‖ ≤ 5*ε := by
  obtain ⟨u,v⟩ := hyp.internal lim t
  obtain ⟨e,f⟩ := hyp.at_cycle t u.le (by linarith)
  let X := mark H w
  let Q := X - X^2 - base H w/2
  have y : ‖1-X-w/2‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [norm_div,Complex.norm_two]
    have g := norm_sub_le (1:ℂ) (mark H w)
    rw [norm_one] at g
    unfold X
    linarith only [g,v,mem_ball_zero_iff.mp t]
  rw [show base H w - 2*Interior.parameter w = -2*Q - (w-2*X)*(1-X-w/2) by
    unfold Q X Interior.parameter; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_two]
  have b := mul_le_mul f y (norm_nonneg _) hyp.positive.le
  unfold Q X
  unfold X at b
  linarith only [e,b]

public lemma bounded (k : x ∈ H.val) : dist x (central H).val * jac H < 5 := by
  rw [← Dirichlet.image] at k
  obtain ⟨w,t,rfl⟩ := k
  rw [← distance]
  exact (hyp.internal lim t).1

end Model

public theorem uniform (o : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → ∀ w ∈ ball (0:ℂ) 1, ‖base H w - 2*Interior.parameter w‖ ≤ ε := by
  obtain ⟨B,p,f⟩ := model (show 0 < min (ε/5) (1/8) by positivity) (by norm_num : (0:ℝ)<5)
  refine ⟨B,p,fun {_ _} h t _ m ↦ ((f h t).cardioid (min_le_right _ _) m).trans ?_⟩
  linarith only [min_le_left (ε/5) (1/8)]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
