module

public import MandelbrotArea.PerturbSeries
import Mathlib.Tactic.Abel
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
# A tangent to a postcritical orbit cannot be approximated in Lipschitz norm
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

@[expose] public def Approximable (S : Set ℂ) (V : ℂ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P univ ∧ P 0 = 0 ∧ Fine S (V-P) ε

public lemma difference (F : ℂ × ℂ → ℂ) (a : ℂ) (V P : ℂ → ℂ) (n : ℕ) :
    sums F a V n - sums F a P n = sums F a (V-P) n := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [sums_step,sums_step,sums_step,← ih,map_sub]
    abel

public lemma Post.rigid (p : Post F a S) (q : EqOn (step F a V) V S)
    (v : V 0 = 0) (d : Fine S (V-P) (1/2))
    (h : AnalyticOnNhd ℂ P univ) (b : P 0 = 0) (hx : x ∈ S) :
    ‖V x‖ ≤ 16 := by
  obtain ⟨K,t⟩ := p.bounded h b
  have e (n : ℕ) : EqOn (sums F a V n) ((n:ℂ) • V) S := by
    induction n with
    | zero =>
      simp only [sums,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_smul]
      exact fun _ _ ↦ rfl
    | succ n ih =>
      rw [sums_step,Nat.cast_succ,add_smul,one_smul]
      intro y hy
      have a := p.respects ih hy
      rw [map_smul,Pi.smul_apply,q hy] at a
      exact congrArg (· + V y) a
  have j (n : ℕ) : ‖sums F a (V-P) n x‖ ≤ n*16 := by
    rw [sums,Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have k (i : ℕ) := p.powers d (by simp [v,b]) i hx
    simpa using Finset.sum_le_sum (s:=Finset.range n) (fun i _ ↦ k i)
  by_contra! l
  obtain ⟨n,r⟩ := exists_nat_gt (K/(‖V x‖-16))
  have y := norm_le_norm_sub_add (sums F a V n x) (sums F a P n x)
  rw [← Pi.sub_apply,difference,e n hx,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_natCast] at y
  linarith only [(div_lt_iff₀ (by linarith only [l])).mp r,t n x hx,j n,y]

public theorem Post.obstruction (p : Post F a S) (v : Tangent F a S V) :
    ¬ Approximable S V := by
  intro t
  let c := 32 / deriv (value F) a
  have z : c ≠ 0 := div_ne_zero (by norm_num) p.reg
  obtain ⟨P,h,b,d⟩ := t (1/2/‖c‖) (by have := norm_pos_iff.mpr z; positivity)
  have q : EqOn (step F a (c • V)) (c • V) S := by
    rw [map_smul]
    exact fun x hx ↦ congrArg (c • ·) (p.eigen v hx)
  have l : Fine S (c • V - c • P) (1/2) := by
    rw [← smul_sub]
    exact d.scale (by rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr z)])
  have k := p.rigid q (by simp [v.zero]) l (fun x hx ↦ analyticAt_const.mul (h _ hx))
    (by simp [b]) p.first
  rw [Pi.smul_apply,smul_eq_mul,v.at_value p,show c * deriv (value F) a = 32 from
    div_mul_cancel₀ _ p.reg] at k
  norm_num at k

end
end MandelbrotArea.Periods.Perturbation
