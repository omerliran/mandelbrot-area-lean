module

public import MandelbrotArea.SurgeryShellRing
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
# Weak second moment of ages for the radially exposed components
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


public theorem count (l : 1 ≤ C) (m : Low c C n)
    (h : ∀ H ∈ I, Eligible c n H d) (p : 0 < B)
    (w : ∀ H ∈ I, B ≤ times n H) :
    I.card * B^2 ≤ 10^68*Prefix.burden c n C (2*d) := by
  have q := one_pos.trans_le (burden_one c n (2*d) l)
  rcases I.eq_empty_or_nonempty with e|e
  · rw [e,Finset.card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨H,j⟩ := e
  have r := (h H j).positive
  let s := B^2*d/(10^66*Prefix.burden c n C (2*d))
  have a : 0 < s := by unfold s; positivity
  have v : 10^66*Prefix.burden c n C (2*d)*s = B^2*d :=
    mul_div_cancel₀ _ (by positivity)
  have k (G : ↑components) (t : G ∈ I) :
      2*s ≤ d ∧ ∃ x : ℂ, dist c x = d-s ∧ ball x (s/2) ⊆ G.val := by
    refine (h G t).common a l m ?_
    rw [v]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le (w G t) 2) r.le
  have b := ring_pack a (k H j).1 (fun G t ↦ (k G t).2)
  apply le_of_mul_le_mul_right _ r
  linarith only [mul_le_mul_of_nonneg_left b q.le,mul_pos q r,congrArg
    (fun x : ℝ ↦ (I.card:ℝ)*x) v]

end Shell

end
end MandelbrotArea.Periods.Surgery
