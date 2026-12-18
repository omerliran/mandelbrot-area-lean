module

public import MandelbrotArea.PerturbLift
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
# Lifting a moving target avoiding the moving critical value
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

namespace Small
variable (h : Small F)
include h

public lemma live (p : ‖s‖ ≤ 9) (q : ‖x‖ ≤ 5) :
    AnalyticAt ℂ (uncurry (act F)) (s,x) := by
  have l : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (z.1,z.2^2)) (s,x) :=
    analyticAt_fst.prod (analyticAt_snd.pow 2)
  exact (h.ana s (by linarith) (x^2) (by rw [norm_pow]; nlinarith [norm_nonneg x])).comp_of_eq l rfl

public lemma slope (p : ‖s‖ ≤ 9) (q : ‖x‖ ≤ 5) :
    deriv (act F s) x = deriv (fun t ↦ F (s,t)) (x^2) * (2*x) := by
  have d := (h.section_near (s:=s) (by linarith)).ana (x^2)
    (by rw [norm_pow]; nlinarith [norm_nonneg x])
  change deriv (fun t ↦ F (s,t^2)) x = _
  simpa [Function.comp_def] using
    (d.differentiableAt.hasDerivAt.comp_of_eq x (hasDerivAt_pow 2 x) rfl).deriv

public lemma slope_zero (p : ‖s‖ ≤ 9) (q : ‖x‖ ≤ 5) :
    deriv (act F s) x = 0 ↔ x = 0 := by
  have j := (h.section_near (s:=s) (by linarith)).regular (x:=x^2)
    (by rw [norm_pow]; nlinarith [norm_nonneg x])
  rw [h.slope p q]
  simp [j]

public lemma unique_value (p : ‖s‖ ≤ 9) (q : ‖x‖ ≤ 5) :
    act F s x = value F s ↔ x = 0 := by
  refine ⟨fun e ↦ ?_,fun e ↦ by rw [e]; rfl⟩
  have l := (h.section_near (s:=s) (by linarith)).inject (x:=x^2) (y:=0^2)
    (by rw [norm_pow]; nlinarith [norm_nonneg x]) (by norm_num) e
  simpa using l

public lemma inverse (o : 0 < r) (q : AnalyticOnNhd ℂ g (ball a r))
    (p : AnalyticOnNhd ℂ f (ball a r))
    (l : ∀ w ∈ ball a r, ‖f w‖ ≤ 9)
    (m : ∀ w ∈ ball a r, ‖g w‖ ≤ 8)
    (e : ∀ w ∈ ball a r, g w ≠ value F (f w))
    (b : ‖x‖ ≤ 5) (d : act F (f a) x = g a) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (ball a r) ∧ u a = x ∧
      ∀ w ∈ ball a r, ‖u w‖ ≤ 5 ∧ act F (f w) (u w) = g w := by
  let A : ℂ × ℂ → ℂ := fun z ↦ F (f z.1,z.2)
  have v (w) (hw : w ∈ ball a r) (t) (ht : ‖t‖ < 32) : AnalyticAt ℂ A (w,t) := by
    have y : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (f z.1,z.2)) (w,t) :=
      ((p _ hw).comp_of_eq (show AnalyticAt ℂ Prod.fst (w,t) from analyticAt_fst)
        rfl).prod analyticAt_snd
    exact (h.ana _ ((l w hw).trans (by norm_num)) t (by linarith)).comp_of_eq y rfl
  have n (w) (hw : w ∈ ball a r) : Near (fun t ↦ A (w,t)) (f w) :=
    h.section_near ((l w hw).trans (by norm_num))
  have k (w) (hw : w ∈ ball a r) : ‖g w - f w‖ ≤ 20 :=
    (norm_sub_le _ _).trans (by linarith only [m w hw,l w hw])
  obtain ⟨y,ay,t⟩ := pull isOpen_ball v n q k
  have u (w) (hw : w ∈ ball a r) : y w ≠ 0 := by
    intro eq
    have j : F (f w,y w) = g w := (t w hw).2.1
    rw [eq] at j
    exact e w hw (by rw [← j,value,act,zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨z,az,_,sq⟩ := ay.exists_root u (by decide : 2 ≠ 0)
  have ma := mem_ball_self (x:=a) o
  have w : (z a)^2 = x^2 := by
    rw [← sq a ma]
    exact (n a ma).inject (t a ma).1.le
      (by rw [norm_pow]; nlinarith [norm_nonneg x]) ((t a ma).2.1.trans d.symm)
  have ex : ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (ball a r) ∧ u a = x ∧
      ∀ w ∈ ball a r, y w = (u w)^2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp w with j|j
    · exact ⟨z,az,j,sq⟩
    · exact ⟨-z,az.neg,by simp [j],by simpa only [Pi.neg_apply,neg_sq] using sq⟩
  obtain ⟨g',ag,base,fg⟩ := ex
  refine ⟨g',ag,base,fun w hw ↦ ⟨?_,?_⟩⟩
  · have j := (t w hw).2.2
    rw [fg w hw,norm_pow] at j
    nlinarith only [j,k w hw]
  · rw [act,← fg w hw]; exact (t _ hw).2.1

end Small

end
end MandelbrotArea.Periods.Perturbation
