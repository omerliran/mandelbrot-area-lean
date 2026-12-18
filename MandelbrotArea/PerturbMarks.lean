module

public import MandelbrotArea.PerturbRoot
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
# The lift on an injective bounded orbit of a critical point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

public structure Post (F : ℂ × ℂ → ℂ) (a : ℂ) (S : Set ℂ) : Prop where
  small : Small F
  param : ‖a‖ ≤ 5
  zero : 0 ∈ S
  bound : ∀ x ∈ S, ‖x‖ ≤ 5
  next : MapsTo (act F a) S S
  inj : InjOn (act F a) S

public structure Motion (S : Set ℂ) (Z : ℂ → ℂ → ℂ) (R : ℝ) : Prop where
  base : ∀ x ∈ S, Z x 0 = x
  zero : ∀ w ∈ ball (0:ℂ) 1, Z 0 w = 0
  ana : ∀ x ∈ S, AnalyticOnNhd ℂ (Z x) (ball 0 1)
  bound : ∀ x ∈ S, ∀ w ∈ ball (0:ℂ) 1, ‖Z x w‖ ≤ R
  inj : ∀ w ∈ ball (0:ℂ) 1, InjOn (fun x ↦ Z x w) S

@[expose] public def dot (Z : ℂ → ℂ → ℂ) (x : ℂ) := deriv (Z x) 0

public lemma origin : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one

public lemma Motion.simple (h : Motion S Z 8) (p : x ∈ S) :
    ‖dot Z x‖ ≤ 16 := by
  have b : MapsTo (Z x) (ball 0 1) (closedBall (Z x 0) 16) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [h.bound x p z hz,h.bound x p _ origin])
  simpa only [dot,div_one] using
    Complex.norm_deriv_le_div_of_mapsTo_ball (h.ana x p).differentiableOn b zero_lt_one

namespace Post
variable (p : Post F a S)
include p

public lemma first : value F a ∈ S := p.next p.zero

public lemma reg : deriv (value F) a ≠ 0 :=
  p.small.value_near.regular (by linarith [p.param])

public lemma lift (l : Motion S Z 8) :
    ∃ f Y, Motion S Y 5 ∧ AnalyticOnNhd ℂ f (ball 0 1) ∧ f 0 = a ∧
      ∀ x ∈ S, ∀ w ∈ ball (0:ℂ) 1, act F (f w) (Y x w) = Z (act F a x) w := by
  obtain ⟨f,hf,v⟩ := p.small.parameter isOpen_ball (l.ana _ p.first) (l.bound _ p.first)
  have fa : f 0 = a := p.small.value_near.inject
    ((v _ origin).1.trans (by norm_num)) (p.param.trans (by norm_num))
      ((v _ origin).2.trans (l.base _ p.first))
  have ex (x : ℂ) : ∃ g : ℂ → ℂ, x ∈ S → AnalyticOnNhd ℂ g (ball 0 1) ∧ g 0 = x ∧
      ∀ w ∈ ball (0:ℂ) 1, ‖g w‖ ≤ 5 ∧ act F (f w) (g w) = Z (act F a x) w := by
    by_cases hx : x ∈ S
    · by_cases h : x = 0
      · subst x
        exact ⟨fun _ ↦ 0,fun _ ↦ ⟨analyticOnNhd_const,rfl,fun w hw ↦
          ⟨by norm_num,(v w hw).2⟩⟩⟩
      have avoid (w) (hw : w ∈ ball (0:ℂ) 1) : Z (act F a x) w ≠ value F (f w) := by
        rw [(v _ hw).2]
        exact fun eq ↦ h (p.inj hx p.zero (l.inj w hw (p.next hx) p.first eq))
      obtain ⟨g,k⟩ := p.small.inverse zero_lt_one (l.ana _ (p.next hx)) hf
        (fun w hw ↦ (v _ hw).1) (l.bound _ (p.next hx)) avoid
        (p.bound x hx) (by rw [fa,l.base _ (p.next hx)])
      exact ⟨g,fun _ ↦ k⟩
    exact ⟨0,fun k ↦ (hx k).elim⟩
  choose Y e using ex
  have d (x) (hx : x ∈ S) (w) (hw : w ∈ ball (0:ℂ) 1) := ((e x hx).2.2 w hw).2
  refine ⟨f,Y,⟨fun x hx ↦ (e x hx).2.1,?_,fun x hx ↦ (e x hx).1,
    fun x hx w hw ↦ ((e x hx).2.2 w hw).1,?_⟩,hf,fa,d⟩
  · intro w hw
    exact (p.small.unique_value (v _ hw).1 ((e 0 p.zero).2.2 w hw).1).mp
      ((d 0 p.zero w hw).trans (v _ hw).2.symm)
  · intro w hw x hx y hy eq
    apply p.inj hx hy
    apply l.inj w hw (p.next hx) (p.next hy)
    exact (d x hx w hw).symm.trans ((congrArg (act F (f w)) eq).trans (d y hy w hw))

end Post

end
end MandelbrotArea.Periods.Perturbation
