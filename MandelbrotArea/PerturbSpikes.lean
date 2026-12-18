module

public import MandelbrotArea.PerturbInterpolation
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
# Approximating a finite collection of isolated values with an error proportional to a vanishing function
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

variable {T U : Set ℂ} {Q A D : ℂ → ℂ}

public structure Weight (S : Set ℂ) (Q : ℂ → ℂ) : Prop where
  bound : ∀ x ∈ S, ‖x‖ ≤ 5
  analytic : AnalyticOnNhd ℂ Q univ
  thin : ∀ r : ℝ, 0 < r → {x | x ∈ S ∧ r ≤ ‖Q x‖}.Finite

namespace Weight
variable (h : Weight S Q)
include h

public lemma spike (nz : Q a ≠ 0) (b : ℂ) (l : 0 < ε) :
    ∃ P, AnalyticOnNhd ℂ P univ ∧
      ∀ x ∈ S, ‖(if x = a then b else 0)-P x‖ ≤ ε*‖Q x‖ := by
  classical
  have p := norm_pos_iff.mpr nz
  let T := {x | x ∈ S ∧ ‖Q a‖/2 ≤ ‖Q x‖}
  obtain ⟨I,u,e,_⟩ := interpolate (h.thin _ (half_pos p)) (fun x ↦ if x = a then b else 0) 0
  obtain ⟨B,m⟩ := (isCompact_closedBall (0:ℂ) 5).exists_bound_of_continuousOn
    (u.continuousOn.mono (subset_univ _))
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  rw [mul_zero] at t
  obtain ⟨n,v⟩ := (t.eventually_lt_const (mul_pos l p)).exists
  refine ⟨fun x ↦ I x*(Q x/Q a)^(n+1),fun x hx ↦
    (u _ hx).mul (((h.analytic x hx).div analyticAt_const nz).pow _),?_⟩
  intro x hx
  dsimp only
  by_cases r : x ∈ T
  · rw [e r]
    by_cases k : x = a
    · subst x
      simp only [ite_true,div_self nz,one_pow,mul_one,sub_self,norm_zero]
      positivity
    simp only [ite_eq_right k,zero_mul,sub_zero,norm_zero]
    positivity
  have k : ‖Q x‖ < ‖Q a‖/2 := lt_of_not_ge (fun j ↦ r ⟨hx,j⟩)
  have d : x ≠ a := by rintro rfl;linarith
  have y : ‖Q x‖/‖Q a‖ ≤ 1/2 := (div_le_iff₀ p).mpr (by linarith only [k])
  have y' : ‖I x‖ * (‖Q x‖/‖Q a‖)^n ≤ ε*‖Q a‖ := by
    have z := m x (mem_closedBall_zero_iff.mpr (h.bound _ hx))
    exact (mul_le_mul z (pow_le_pow_left₀ (by positivity) y n) (by positivity)
      ((norm_nonneg _).trans z)).trans v.le
  rw [ite_eq_right d,zero_sub,norm_neg,norm_mul,norm_pow,norm_div,pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right y' (by positivity : 0 ≤ ‖Q x‖/‖Q a‖)).trans_eq
    (by field_simp)

public lemma finite (t : T.Finite) (v : ∀ x ∈ T, Q x ≠ 0) (V : ℂ → ℂ) (l : 0 < ε) :
    ∃ P, AnalyticOnNhd ℂ P univ ∧ ∀ x ∈ S, ‖T.indicator V x-P x‖ ≤ ε*‖Q x‖ := by
  classical
  induction T, t using Set.Finite.induction_on generalizing ε with
  | empty => exact ⟨fun _ ↦ 0,analyticOnNhd_const,fun x _ ↦ by simp; positivity⟩
  | @insert a T ha t ih =>
    obtain ⟨I,u,i⟩ := ih (fun x hx ↦ v x (mem_insert_of_mem _ hx)) (half_pos l)
    obtain ⟨J,w,j⟩ := h.spike (v _ (mem_insert _ _)) (V a) (half_pos l)
    refine ⟨I+J,u.add w,fun x hx ↦ ?_⟩
    have d : (insert a T).indicator V x - (I+J) x =
        T.indicator V x-I x + ((if x = a then V a else 0)-J x) := by
      by_cases e : x = a
      · subst x
        simp [ha]
        ring
      simp [indicator,e]
      ring
    rw [d]
    exact (norm_add_le _ _).trans (by linarith only [i x hx,j x hx])

end Weight

end
end MandelbrotArea.Periods.Perturbation
