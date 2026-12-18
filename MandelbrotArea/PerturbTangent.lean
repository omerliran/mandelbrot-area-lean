module

public import MandelbrotArea.PerturbMarks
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
# The linear action on velocities of lifted motions
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

@[expose] public def coeff (F : ℂ × ℂ → ℂ) (a x : ℂ) :=
  deriv (fun s ↦ act F s x) a / deriv (value F) a

@[expose] public def step (F : ℂ × ℂ → ℂ) (a : ℂ) :
    (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun V x := (V (act F a x) - coeff F a x * V (value F a)) / deriv (act F a) x
  map_add' := by
    intro V W; ext x : 1
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c V; ext x : 1
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

public structure Tangent (F : ℂ × ℂ → ℂ) (a : ℂ) (S : Set ℂ) (V : ℂ → ℂ) : Prop where
  zero : V 0 = 0
  next : ∀ x ∈ S, V (act F a x) =
    deriv (fun s ↦ act F s x) a + deriv (act F a) x * V x

public lemma Tangent.at_value (v : Tangent F a S V) (p : Post F a S) :
    V (value F a) = deriv (value F) a := by
  have d := v.next 0 p.zero
  rw [v.zero,mul_zero,add_zero] at d
  exact d

namespace Post
variable (p : Post F a S)
include p

public lemma respects (q : EqOn V W S) : EqOn (step F a V) (step F a W) S := by
  intro x hx
  simp only [step,LinearMap.coe_mk,AddHom.coe_mk,q (p.next hx),q p.first]

public lemma eigen (v : Tangent F a S V) : EqOn (step F a V) V S := by
  intro x hx
  have h := p.small.slope_zero (p.param.trans (by norm_num)) (p.bound _ hx)
  change (V (act F a x) - coeff F a x * V (value F a)) / deriv (act F a) x = V x
  by_cases d : x = 0
  · rw [h.mpr d,div_zero,d,v.zero]
  rw [v.next x hx,coeff,v.at_value p,div_mul_cancel₀ _ p.reg,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (mt h.mp d)]

public lemma velocity (l : Motion S Z 8) :
    ∃ Y, Motion S Y 5 ∧ EqOn (dot Y) (step F a (dot Z)) S := by
  obtain ⟨f,Y,r,hf,fa,d⟩ := p.lift l
  have path (x) (hx : x ∈ S) :
      dot Z (act F a x) = deriv (fun s ↦ act F s x) a * deriv f 0 +
        deriv (act F a) x * dot Y x := by
    have w := along_pair (p.small.live (p.param.trans (by norm_num)) (p.bound _ hx))
      (hf _ origin).differentiableAt.hasDerivAt
      (r.ana x hx _ origin).differentiableAt.hasDerivAt fa (r.base x hx)
    exact (w.congr_of_eventuallyEq (show Z (act F a x) =ᶠ[𝓝 0]
      fun z ↦ act F (f z) (Y x z) from by
      filter_upwards [ball_mem_nhds _ zero_lt_one] with z hz using (d x hx z hz).symm)).deriv
  have at0 : dot Y 0 = 0 := by
    have eq : Y 0 =ᶠ[𝓝 0] fun _ ↦ 0 :=
      mem_of_superset (ball_mem_nhds _ zero_lt_one) r.zero
    rw [dot,eq.deriv_eq,deriv_const']
  have f0 : dot Z (value F a) = deriv (value F) a * deriv f 0 := by
    have e := path 0 p.zero
    rw [at0,mul_zero,add_zero] at e
    exact e
  refine ⟨Y,r,fun x hx ↦ ?_⟩
  change dot Y x = (dot Z (act F a x) - coeff F a x * dot Z (value F a)) / deriv (act F a) x
  have h := p.small.slope_zero (p.param.trans (by norm_num)) (p.bound _ hx)
  by_cases d : x = 0
  · rw [h.mpr d,div_zero,d,at0]
  rw [path x hx,coeff,f0,← mul_assoc (deriv (fun s ↦ act F s x) a / _),
    div_mul_cancel₀ _ p.reg,add_sub_cancel_left,mul_div_cancel_left₀ _ (mt h.mp d)]

end Post

end
end MandelbrotArea.Periods.Perturbation
