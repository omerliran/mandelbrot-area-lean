module

public import MandelbrotArea.PerturbTangent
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
# Analytic iteration along a confined orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public structure Confined (F : ℂ × ℂ → ℂ) (a x : ℂ) : Prop where
  small : Small F
  param : ‖a‖ ≤ 5
  bound : ∀ i : ℕ, ‖(act F a)^[i] x‖ ≤ 5

@[expose] public def turn (F : ℂ × ℂ → ℂ) (n : ℕ) (a x : ℂ) :=
  (act F a)^[n] x

@[expose] public def mult (F : ℂ × ℂ → ℂ) (n : ℕ) (a x : ℂ) :=
  deriv ((act F a)^[n]) x

@[expose] public def track (F : ℂ × ℂ → ℂ) (a : ℂ) (i : ℕ) :=
  (act F a)^[i] 0

@[expose] public def speed (F : ℂ × ℂ → ℂ) (a : ℂ) (i : ℕ) :=
  deriv (fun s ↦ track F s i) a

public lemma next_track (F : ℂ × ℂ → ℂ) (a : ℂ) (i : ℕ) :
    track F a (i+1) = act F a (track F a i) :=
  iterate_succ_apply' _ _ _

namespace Confined
variable (h : Confined F a x)
include h

public lemma start : ‖x‖ ≤ 5 := h.bound 0

public lemma small_param : ‖a‖ ≤ 9 := h.param.trans (by norm_num)

public lemma shift (i : ℕ) : Confined F a ((act F a)^[i] x) := by
  refine ⟨h.small,h.param,fun j ↦ ?_⟩
  rw [← iterate_add_apply]
  exact h.bound _

public lemma analytic (n : ℕ) : AnalyticAt ℂ (uncurry (turn F n)) (a,x) := by
  induction n with
  | zero => exact analyticAt_snd
  | succ n ih =>
    have v : (uncurry (turn F (n+1))) =
        (uncurry (act F)) ∘ fun z ↦ (z.1,uncurry (turn F n) z) := by
      funext z
      exact iterate_succ_apply' _ _ _
    rw [v]
    exact (h.small.live h.small_param (h.bound n)).comp_of_eq (analyticAt_fst.prod ih) rfl

public lemma weight (n : ℕ) : AnalyticAt ℂ (uncurry (mult F n)) (a,x) :=
  (h.analytic n).deriv2

public lemma slice (n : ℕ) : AnalyticAt ℂ ((act F a)^[n]) x :=
  (h.analytic n).comp_of_eq
    (show AnalyticAt ℂ (fun z ↦ (a,z)) x from analyticAt_const.prod analyticAt_id) rfl

public lemma chain (i j : ℕ) :
    mult F (i+j) a x = mult F i a ((act F a)^[j] x) * mult F j a x := by
  rw [mult,iterate_add]
  exact (((h.shift j).slice i).differentiableAt.hasDerivAt.comp_of_eq x
    (h.slice j).differentiableAt.hasDerivAt rfl).deriv

end Confined
namespace Confined
variable (h : Confined F a 0)
include h

public lemma path (i : ℕ) : AnalyticAt ℂ (fun s ↦ track F s i) a :=
  (h.analytic i).comp_of_eq
    (show AnalyticAt ℂ (fun z ↦ (z,(0:ℂ))) a from analyticAt_id.prod analyticAt_const) rfl

public lemma next_speed (i : ℕ) :
    speed F a (i+1) = deriv (fun s ↦ act F s (track F a i)) a +
      deriv (act F a) (track F a i) * speed F a i := by
  have q := along_pair (h.small.live h.small_param (h.bound i))
    (hasDerivAt_id' a) (h.path i).differentiableAt.hasDerivAt rfl rfl
  rw [mul_one] at q
  simp only [speed,next_track]
  exact q.deriv

end Confined

end
end MandelbrotArea.Periods.Perturbation
