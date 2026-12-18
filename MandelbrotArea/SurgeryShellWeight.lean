module

public import MandelbrotArea.SurgeryShellCount
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A uniform tail bound for total multiplicity in the exposed layer
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shell

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


private theorem finite_tail (l : 1 ≤ C) (m : Low c C n)
    (h : ∀ H ∈ I, Eligible c n H d) (p : 0 < B)
    (w : ∀ H ∈ I, B ≤ times n H) (a : n < 2^k * B) :
    B * (∑ G ∈ I, times n G) ≤ 4*10^68*Prefix.burden c n C (2*d) := by
  induction k generalizing B I with
  | zero =>
    rw [pow_zero,one_mul] at a
    have e : I = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro G j
      have y : times n G ≤ n := by
        unfold times
        exact_mod_cast Nat.div_le_self n (period G)
      exact a.not_ge ((w G j).trans y)
    rw [e,Finset.sum_empty,mul_zero]
    have q := one_pos.trans_le (burden_one c n (2*d) l)
    positivity
  | succ k ih =>
    let f := fun G ↦ 2*B ≤ times n G
    have b := ih (I:=I.filter f) (B:=2*B) (fun G j ↦ h _ (Finset.mem_filter.mp j).1)
      (by positivity) (fun _ j ↦ (Finset.mem_filter.mp j).2) (by rwa [pow_succ,mul_assoc] at a)
    let J := I.filter (fun G ↦ ¬ f G)
    have t : (∑ G ∈ J, times n G) ≤ J.card * (2*B) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun G j ↦ (lt_of_not_ge
        (show ¬ 2*B ≤ times n G from (Finset.mem_filter.mp j).2)).le
    have v := count l m (I:=J) (fun G j ↦ h _ (Finset.mem_filter.mp j).1)
      p (fun G j ↦ w _ (Finset.mem_filter.mp j).1)
    rw [← Finset.sum_filter_add_sum_filter_not I f]
    linarith only [b,v,mul_le_mul_of_nonneg_left t p.le]

public theorem weight (l : 1 ≤ C) (m : Low c C n)
    (h : ∀ H ∈ I, Eligible c n H d) (p : 0 < B)
    (w : ∀ H ∈ I, B ≤ times n H) :
    B * (∑ G ∈ I, times n G) ≤ 4*10^68*Prefix.burden c n C (2*d) := by
  obtain ⟨k,v⟩ := pow_unbounded_of_one_lt (n/B) (show (1:ℝ) < 2 by norm_num)
  exact finite_tail l m h p w ((div_lt_iff₀ p).mp v)

end Shell

end
end MandelbrotArea.Periods.Surgery
