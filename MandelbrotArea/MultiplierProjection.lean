module

public import MandelbrotArea.Neutral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Projecting prescribed multipliers to parameter space

Keep both the parameter and the multiplier free in the resultant.
Each fiber over a multiplier of modulus one is nontrivial as a
polynomial equation in the parameter, by specialization at zero.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.NeutralCycle
noncomputable section

variable {c p z b : ℂ} {m n q : ℕ} {r : ℝ}

open MvPolynomial

@[expose] public def applyPair (P : MvPolynomial Bool ℂ) (b c : ℂ) :=
  eval (fun i : Bool ↦ if i then b else c) P

private lemma pair_regular (P : MvPolynomial Bool ℂ) :
    Continuous (fun x : ℂ × ℂ ↦ applyPair P x.1 x.2) ∧
    ∀ b c, AnalyticAt ℂ (applyPair P b) c := by
  unfold applyPair
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact ⟨continuous_const,fun _ _ ↦ analyticAt_const⟩
  | add P Q u v =>
    simp only [map_add]
    exact ⟨u.1.add v.1,fun b c ↦ (u.2 b c).add (v.2 b c)⟩
  | mul_X P i u =>
    simp only [map_mul,eval_X]
    cases i
    · exact ⟨u.1.mul continuous_snd,fun b c ↦ (u.2 b c).mul analyticAt_id⟩
    · exact ⟨u.1.mul continuous_fst,fun b c ↦ (u.2 b c).mul analyticAt_const⟩

@[expose] public def equation (q : ℕ) :=
  applyPair (innerRes (X false : MvPolynomial Bool ℂ) 1 (X true) q)

public theorem joint (q : ℕ) : Continuous (fun x : ℂ × ℂ ↦ equation q x.1 x.2) :=
  (pair_regular _).1

public theorem entire (q : ℕ) (b c : ℂ) : AnalyticAt ℂ (equation q b) c :=
  (pair_regular _).2 b c

public theorem equation_iff (h : 0 < q) :
    equation q b c = 0 ↔ ∃ p, (orbit c p q).1 = p ∧ (orbit c p q).2 = b := by
  rw [equation,applyPair,inner_iff _ _ _ _ h]
  simp [eq_comm]

public theorem isolated (h : 0 < q) (a : ‖b‖ = 1) (c : ℂ) :
    ∀ᶠ z in 𝓝[≠] c, equation q b z ≠ 0 := by
  rcases (entire q b c).eventually_eq_zero_or_eventually_ne_zero with l|l
  · have w : AnalyticOnNhd ℂ (equation q b) univ := fun z _ ↦ entire _ _ _
    have e := w.eqOn_of_preconnected_of_eventuallyEq
      (g := 0) analyticOnNhd_const isPreconnected_univ (mem_univ c) l
    obtain ⟨p,v,u⟩ := (equation_iff h).mp (e (mem_univ 0))
    exact False.elim (origin_excluded h zero_lt_one le_rfl
      (pair_of_level ⟨p,v,by rw [u,a]⟩))
  · exact l

end
end MandelbrotArea.Periods.NeutralCycle
