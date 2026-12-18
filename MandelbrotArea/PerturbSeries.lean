module

public import MandelbrotArea.PerturbDrift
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
# Uniformly bounded partial sums of lifted entire fields
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

@[expose] public def sums (F : ℂ × ℂ → ℂ) (a : ℂ) (P : ℂ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (step F a)^[i] P

public lemma sums_step (F : ℂ × ℂ → ℂ) (a : ℂ) (P : ℂ → ℂ) (n : ℕ) :
    sums F a P (n+1) = step F a (sums F a P n) + P := by
  rw [sums,sums,Finset.sum_range_succ',map_sum]
  simp only [iterate_succ_apply',iterate_zero_apply]

namespace Post
variable (p : Post F a S)
include p

public lemma powers (d : Fine S V (1/2)) (b : V 0 = 0) (n : ℕ) (hx : x ∈ S) :
    ‖(step F a)^[n] V x‖ ≤ 16 := by
  suffices ∃ Z, Motion S Z 8 ∧ EqOn (dot Z) ((step F a)^[n] V) S by
    obtain ⟨Z,l,e⟩ := this
    exact (e hx) ▸ l.simple hx
  induction n with
  | zero =>
    obtain ⟨Z,l,e⟩ := p.start d b
    exact ⟨Z,l,fun x _ ↦ congrFun e x⟩
  | succ n ih =>
    obtain ⟨Z,l,e⟩ := ih
    obtain ⟨Y,k,r⟩ := p.velocity l
    rw [iterate_succ']
    exact ⟨Y,⟨k.base,k.zero,k.ana,fun x h w hw ↦
      (k.bound _ h _ hw).trans (by norm_num),k.inj⟩,r.trans (p.respects e)⟩

public lemma series (h : AnalyticOnNhd ℂ P univ) (b : P 0 = 0)
    (d : Fine (closedBall 0 5) P (1/2)) (n : ℕ) :
    ∃ Z, Motion S Z 8 ∧ EqOn (dot Z) (sums F a P n) S := by
  induction n with
  | zero =>
    obtain ⟨Z,l,e⟩ := p.start (V:=0) (by
      intro x _ y _
      simp only [Pi.zero_apply,sub_zero,norm_zero]
      positivity) rfl
    simp only [sums,Finset.range_zero,Finset.sum_empty]
    exact ⟨Z,l,fun x _ ↦ congrFun e x⟩
  | succ n ih =>
    obtain ⟨Z,l,e⟩ := ih
    obtain ⟨Y,k,r⟩ := p.velocity l
    obtain ⟨W,v,t⟩ := k.drift h d b
    rw [sums_step]
    exact ⟨W,v,t.trans (fun x hx ↦ congrArg (· + P x) ((r.trans (p.respects e)) hx))⟩

public theorem bounded (h : AnalyticOnNhd ℂ P univ) (b : P 0 = 0) :
    ∃ K : ℝ, ∀ n, ∀ x ∈ S, ‖sums F a P n x‖ ≤ K := by
  obtain ⟨c,hc,f⟩ := drift_size h
  have g : AnalyticOnNhd ℂ (c • P) univ := fun z hz ↦ analyticAt_const.mul (h z hz)
  refine ⟨16/‖c‖,fun n x hx ↦ ?_⟩
  obtain ⟨Z,l,r⟩ := p.series g (by simp [b]) f n
  have t : sums F a (c • P) n = c • sums F a P n := by
    clear r
    induction n with
    | zero => simp [sums]
    | succ n ih => rw [sums_step,sums_step,ih,map_smul,smul_add]
  have u := l.simple hx
  rw [r hx,t,Pi.smul_apply,smul_eq_mul,norm_mul,mul_comm] at u
  exact (le_div_iff₀ (norm_pos_iff.mpr hc)).mpr u

end Post

end
end MandelbrotArea.Periods.Perturbation
