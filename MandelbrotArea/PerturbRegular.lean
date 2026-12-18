module

public import MandelbrotArea.PerturbStable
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
# Nonvanishing of the multiplier derivative including superattracting parameters
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public lemma Inside.rest (h : Inside F k a 0) :
    mult F (k-1) a (act F a 0) ≠ 0 := by
  suffices ∀ n < k, mult F n a (act F a 0) ≠ 0 from this _ (Nat.sub_lt h.pos one_pos)
  intro n
  induction n with
  | zero => simp [mult]
  | succ n ih =>
    intro l
    have y : Confined F a (act F a 0) := h.shift 1
    have p : (act F a)^[n] (act F a 0) ≠ 0 := h.early _ ⟨Nat.succ_pos n,l⟩
    rw [Nat.add_comm n 1,y.chain]
    exact mul_ne_zero (mt (h.small.slope_zero h.small_param (y.bound n)).mp p)
      (ih (by omega))

namespace Moving
variable (h : Moving F k a f)
include h

public lemma at_center (e : f a = 0) :
    deriv (fun t ↦ mult F k t (f t)) a ≠ 0 := by
  have c : Inside F k a 0 := e ▸ h.inside
  have u : deriv f a ≠ 0 := by
    have d := h.speed
    rw [h.inside.critical e,sub_zero,one_mul,e] at d
    rw [d]
    exact center c.toConfined c.pos c.exact
  let B := fun t z ↦ deriv (fun x ↦ F (t,x)) z
  let R := fun t ↦ mult F (k-1) t (act F t (f t))
  let D := fun t ↦ B t (f t^2)
  have l : AnalyticAt ℂ R a :=
    ((h.inside.shift 1).weight (k-1)).comp_of_eq (analyticAt_id.prod (h.trace 1)) rfl
  have j : AnalyticAt ℂ D a := by
    have d : AnalyticAt ℂ (uncurry (curry F)) (a,f a^2) :=
      c.small.ana _ (c.param.trans (by norm_num)) _ (by rw [e];norm_num)
    exact d.deriv2.comp_of_eq (analyticAt_id.prod (h.analytic.pow 2)) rfl
  have b : R a ≠ 0 := by unfold R;rw [e];exact c.rest
  have p : D a ≠ 0 := (c.small.section_near (s:=a) (c.param.trans (by norm_num))).regular
    (by rw [e];norm_num)
  have q : (fun t ↦ mult F k t (f t)) =ᶠ[𝓝 a] fun t ↦ (R t*D t)*(2*f t) := by
    filter_upwards [h.stable] with t ht
    have r := ht.toConfined.chain (k-1) 1
    rw [Nat.sub_add_cancel ht.pos] at r
    rw [r,show mult F 1 t (f t) = D t*(2*f t) from
      ht.small.slope ht.small_param ht.start,← mul_assoc]
    rfl
  have d := (l.fun_mul j).differentiableAt.hasDerivAt.fun_mul
    (h.analytic.differentiableAt.hasDerivAt.const_mul 2)
  rw [q.deriv_eq,d.deriv,e,mul_zero,mul_zero,zero_add]
  exact mul_ne_zero (mul_ne_zero b p) (mul_ne_zero two_ne_zero u)

public theorem regular : deriv (fun t ↦ mult F k t (f t)) a ≠ 0 := by
  by_cases p : mult F k a (f a) = 0
  · obtain ⟨i,_,e⟩ := h.inside.critical_iff.mp p
    have q : (fun s ↦ mult F k s ((act F s)^[i] (f s))) =ᶠ[𝓝 a]
        fun s ↦ mult F k s (f s) := h.stable.mono fun _ t ↦ t.weight i
    rw [← q.deriv_eq]
    exact (h.rotate i).at_center e
  exact h.nonzero p

end Moving

end
end MandelbrotArea.Periods.Perturbation
