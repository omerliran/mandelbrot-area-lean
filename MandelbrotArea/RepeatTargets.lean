module

public import MandelbrotArea.FiniteCritical
public import MandelbrotArea.RepeatQuotient
public import MandelbrotArea.LogarithmicLift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two orbit relations force a uniform spacing estimate

The two values 0 and −1 of the continued quotient correspond to
a new center and to a strictly preperiodic critical orbit. The
same constant works at every multiple of every period.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

@[expose] public def Target (n k : ℕ) (c : ℂ) : Prop :=
  critical n c ≠ 0 ∧
    ((point c 0 ((n+1)*(k+2)) = 0 ∧ c ∈ centers) ∨
     (point c 0 ((n+1)*(k+2)) = -critical n c ∧ finiteCritical c ∧ c ∈ exceptional))

public theorem target_iff :
    Target n k c ↔ ratio n (k+1) c = 0 ∨ ratio n (k+1) c = -1 := by
  have e : point c 0 ((n+1)*(k+2)) = critical n c * ratio n (k+1) c := multiple _ _ _
  constructor
  · rintro ⟨l,⟨b,_⟩|⟨b,_⟩⟩
    · exact Or.inl ((mul_eq_zero.mp (e.symm.trans b)).resolve_left l)
    · exact Or.inr (mul_left_cancel₀ l (by rw [← e,b,mul_neg_one]))
  intro j
  have m : critical n c ≠ 0 := by
    intro h
    rw [at_zero h] at j
    norm_num at j
  refine ⟨m,?_⟩
  rcases j with t|t
  · rw [t,mul_zero] at e
    refine Or.inl ⟨e,⟨(n+1)*(k+2)-1,?_⟩⟩
    rw [← zero_start,Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (k+1)))]
    exact e
  · rw [t,mul_neg_one] at e
    refine Or.inr ⟨e,?_⟩
    have l : point c 0 (n+1) = critical n c := zero_start _ _
    exact opposite (j := (n+1)*(k+1)) (i := n+1)
      (by rw [← Nat.mul_succ,e,l]) (by positivity) (by rwa [l])

public theorem spacing (e : critical n a = 0) (p : 0 < r)
    (v : ∀ z ∈ ball a r, ¬ Target n k z) :
    r * ‖centerDerivative a n‖ ≤ 25344 := by
  have b : AnalyticOnNhd ℂ (fun z ↦ -ratio n (k+1) z) (ball a r) :=
    fun z _ ↦ (analytic n _ z).neg
  have l (z) (hz : z ∈ ball a r) := not_or.mp (mt target_iff.mpr (v _ hz))
  have t := Schottky.schottky b p (fun z hz ↦ neg_ne_zero.mpr (l z hz).1)
    (fun z hz y ↦ (l z hz).2 (neg_eq_iff_eq_neg.mp y))
  rw [← derivative e k,norm_mul,Complex.norm_two]
  rw [((analytic n (k+1) a).differentiableAt.hasDerivAt.fun_neg.deriv),norm_neg,at_zero e,
    norm_neg,norm_one,Real.log_one,abs_zero] at t
  linarith

public theorem nearby (e : critical n a = 0) (f : ∀ i < n, critical i a ≠ 0) (k : ℕ) :
    ∃ c, Target n k c ∧ dist c a * ‖centerDerivative a n‖ < 25345 := by
  have b := norm_pos_iff.mpr (centerDerivative_ne e f)
  by_contra! u
  have h := spacing (k:=k) e (by positivity : 0 < 25345/‖centerDerivative a n‖)
    fun z hz v ↦ (u z v).not_gt ((lt_div_iff₀ b).mp (mem_ball.mp hz))
  rw [div_mul_cancel₀ _ b.ne'] at h
  norm_num at h

end
end MandelbrotArea.Periods.ReturnRatio
