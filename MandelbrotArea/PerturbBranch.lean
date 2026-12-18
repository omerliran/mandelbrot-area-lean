module

public import MandelbrotArea.PerturbRotation
import Mathlib.Analysis.Calculus.Deriv.Shift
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
# Moving periodic points and centered returns
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public lemma analytic_slice (h : AnalyticAt ℂ (uncurry (turn F k)) (a,x)) :
    AnalyticAt ℂ ((act F a)^[k]) x :=
  h.comp_of_eq (show AnalyticAt ℂ (fun z ↦ (a,z)) x from analyticAt_const.prod analyticAt_id) rfl

public lemma mult_chain (h : AnalyticAt ℂ (uncurry (turn F k)) (a,x))
    (d : AnalyticAt ℂ (uncurry (turn F i)) (a,(act F a)^[k] x)) :
    mult F (i+k) a x = mult F i a ((act F a)^[k] x) * mult F k a x := by
  rw [mult,iterate_add]
  exact ((analytic_slice d).differentiableAt.hasDerivAt.comp_of_eq x
    (analytic_slice h).differentiableAt.hasDerivAt rfl).deriv

@[expose] public def around (F : ℂ × ℂ → ℂ) (k : ℕ) (f : ℂ → ℂ) (z : ℂ × ℂ) :=
  (act F z.1)^[k] (z.2 + f z.1) - f z.1

public lemma around_weight (F : ℂ × ℂ → ℂ) (k : ℕ) (f : ℂ → ℂ) (s : ℂ) :
    deriv (fun w ↦ around F k f (s,w)) 0 = mult F k s (f s) := by
  simp only [around,deriv_sub_const,deriv_comp_add_const,zero_add,mult]

namespace Moving
variable (h : Moving F k a f)
include h

public lemma trace (i : ℕ) : AnalyticAt ℂ (fun s ↦ (act F s)^[i] (f s)) a :=
  (h.inside.analytic i).comp_of_eq (analyticAt_id.prod h.analytic) rfl

public lemma rotate (i : ℕ) : Moving F k a (fun s ↦ (act F s)^[i] (f s)) := by
  refine ⟨h.inside.rotate i,h.trace i,?_⟩
  filter_upwards [h.fixes] with s hs
  rw [← iterate_add_apply,add_comm,iterate_add_apply,hs]

public lemma positive (j : mult F k a (f a) ≠ 0) (i : ℕ) :
    mult F i a (f a) ≠ 0 := by
  induction i with
  | zero => simp [mult]
  | succ i ih =>
    have d := h.inside.rotate i
    have v := d.toConfined.chain (k-1) 1
    rw [Nat.sub_add_cancel h.inside.pos,h.inside.weight] at v
    rw [Nat.add_comm i 1,h.inside.chain]
    exact mul_ne_zero (right_ne_zero_of_mul (v ▸ j)) ih

public lemma weight (j : mult F k a (f a) ≠ 0) (i : ℕ) :
    (fun s ↦ mult F k s ((act F s)^[i] (f s))) =ᶠ[𝓝 a] fun s ↦ mult F k s (f s) := by
  have c : ContinuousAt (fun s ↦ (s,f s)) a :=
    continuousAt_id.prodMk_nhds h.analytic.continuousAt
  have m : ContinuousAt (fun s ↦ (s,(act F s)^[i] (f s))) a :=
    continuousAt_id.prodMk_nhds (h.trace i).continuousAt
  have p : ContinuousAt (fun s ↦ mult F i s (f s)) a :=
    (h.inside.toConfined.weight i).continuousAt.comp_of_eq c rfl
  filter_upwards [h.fixes,c.eventually (h.inside.analytic k).eventually_analyticAt,
    c.eventually (h.inside.analytic i).eventually_analyticAt,
    m.eventually ((h.inside.rotate i).analytic k).eventually_analyticAt,
    p.eventually_ne (h.positive j i)] with s hs k' i' v u
  have l : AnalyticAt ℂ (uncurry (turn F i)) (s,(act F s)^[k] (f s)) := by rw [hs];exact i'
  have b := mult_chain (a:=s) (x:=f s) (i:=k) (k:=i) i' v
  rw [Nat.add_comm k i,mult_chain k' l,hs] at b
  exact mul_right_cancel₀ u (b.symm.trans (mul_comm _ _))

public lemma centered (j : mult F k a (f a) ≠ 0)
    (d : deriv (fun s ↦ mult F k s (f s)) a = 0) : Stationary (around F k f) a := by
  have u : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ f z.1) (a,0) :=
    h.analytic.comp_of_eq (show AnalyticAt ℂ Prod.fst (a,(0:ℂ)) from analyticAt_fst) rfl
  have e : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (z.1,z.2+f z.1)) (a,0) :=
    analyticAt_fst.prod (analyticAt_snd.add u)
  refine ⟨((h.inside.analytic k).comp_of_eq e (by simp)).sub u,?_,?_,?_⟩
  · filter_upwards [h.fixes] with s hs
    simp [around,hs]
  · rwa [around_weight]
  · simpa only [around_weight] using d

end Moving

end
end MandelbrotArea.Periods.Perturbation
