module

public import MandelbrotArea.PackedLoss
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Capturing a middle part of the annulus
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

variable {X : ℕ → ℂ} {F : ℕ → ℝ}

public lemma Trail.prefix (h : Trail c R τ X n r) (s : InfiniteReturns c) (p : 0 < R)
    (u : 0 < τ) (w : r < 65*R)
    (l : ∀ i < n, ∀ a, Hit c R τ X i a → 1048576 ≤ τ*R*‖dyn c i‖) :
    ∃ j ≤ n, ∃ b, Trail c R τ X j b ∧ 64*R < b ∧ b < 65*R := by
  induction h with
  | start => linarith
  | skip _ ih =>
    obtain ⟨j,t,q,a⟩ := ih w (fun i d ↦ l i (by omega))
    exact ⟨j,by omega,q,a⟩
  | @drop i a h b ih =>
    rcases lt_or_ge a (65*R) with v|v
    · obtain ⟨j,t,q,a⟩ := ih v (fun i d ↦ l i (by omega))
      exact ⟨j,by omega,q,a⟩
    exact ⟨_,le_rfl,_,h.drop b,by linarith [b.high s p u (l _ i.lt_succ_self _ b)],w⟩

public lemma Hit.charge_pos (h : Hit c R τ X i r) (u : 0 < τ) :
    0 ≤ charge c τ r i := by
  have l := sub_pos.mpr h.lt
  unfold charge
  positivity

public lemma Hit.mass (h : Hit c R τ X i r) (s : InfiniteReturns c) (u : 0 < τ) :
    τ*(r-‖critical i c‖) ≤ 134217728*R *
      (charge c τ r i * ‖(dyn c (i+1))⁻¹‖) := by
  have a : τ*(r-‖critical i c‖) = 524288*charge c τ r i * ‖(dyn c i)⁻¹‖ := by
    have v := norm_pos_iff.mpr (s.nonzero i)
    rw [charge,norm_inv]
    field_simp
  conv_lhs => rw [a,cost_identity s i]
  have b := mul_le_mul_of_nonneg_right (h.lt.le.trans h.2.1)
    (mul_nonneg (h.charge_pos u) (norm_nonneg (dyn c (i+1))⁻¹))
  linarith only [b]

public lemma mass (s : InfiniteReturns c) (p : 0 < R) (u : 0 < τ)
    (h : Intervals c R τ X n r I F)
    (t : ∑ i ∈ I, (F i-‖critical i c‖) = 128*R-r) (a : r < 65*R) :
    τ/4194304 < ∑ i ∈ I, (charge c τ (F i) i * ‖(dyn c (i+1))⁻¹‖) := by
  have e := Finset.sum_le_sum (s:=I) (fun i l ↦ ((h.hits i l).2.1).mass s u)
  rw [← Finset.mul_sum,← Finset.mul_sum,t] at e
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [e,mul_lt_mul_of_pos_left a u,mul_pos u p]

end
end MandelbrotArea.Periods.Renorm.Contraction
