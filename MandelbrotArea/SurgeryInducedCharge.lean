module

public import MandelbrotArea.SurgeryInducedTrack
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
# Optimal comparison on a pair of induced segments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}

namespace Track
variable (h₀ : Track c q S W n) (P : Coordinates (quad c '' S))
include h₀

open Optimal Real

public theorem segment (l : i < n)
    (p : 0 < R) (w : ∀ j < n-i, R ≤ P.sep (critical (j*q) c) (critical (n*q) c)) :
    theta P c q i ≤
      ((R^Optimal.share+P.sep (critical (i*q) c) (critical (n*q) c)^Optimal.share)/R^Optimal.share)^Optimal.exponent *
        theta P c q n := by
  by_cases e : critical (i*q) c = critical (n*q) c
  · have f : P.sep (critical (i*q) c) (critical (n*q) c) = 0 := by
      rw [Coordinates.sep,e,P.loc_self (h₀.inside n le_rfl),norm_zero]
    rw [f,zero_rpow Optimal.share_pos.ne',add_zero,div_self (rpow_pos_of_pos p Optimal.share).ne',
      one_rpow,one_mul]
    exact h₀.same P l e
  have k := h₀.inside n le_rfl
  have v := (w 0 (Nat.sub_pos_of_lt l)).trans (P.bound (h₀.inside 0 (Nat.zero_le _)) k).le
  obtain ⟨b,d,u,a⟩ := Optimal.scale (P.distinct (h₀.inside i l.le) k e) p
  apply (mul_le_mul_iff_right₀ (mul_pos d p)).mp
  rw [← mul_assoc (b*R)]
  exact (h₀.test P l p v w d u).trans (mul_le_mul_of_nonneg_right a (theta_nonneg _ _ _ _))

public theorem charge (l : i < n)
    (p : 0 < R) (w : ∀ j < n-i, R ≤ P.sep (critical (j*q) c) (critical (n*q) c))
    (a : 1 ≤ ((i:ℝ)+1)^Optimal.exponent * theta P c q i)
    (d : ((n:ℝ)+1)^Optimal.exponent * theta P c q n < 1) :
    ((n:ℝ)+1)*R^Optimal.share <
      ((i:ℝ)+1)*(R^Optimal.share+P.sep (critical (i*q) c) (critical (n*q) c)^Optimal.share) := by
  have k := rpow_pos_of_pos p Optimal.share
  rw [← lt_div_iff₀ k,mul_div_assoc]
  have b : 0 ≤ P.sep (critical (i*q) c) (critical (n*q) c) := norm_nonneg _
  apply (Real.rpow_lt_rpow_iff (by positivity) (by positivity) Optimal.exponent_pos).mp
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have j := a.trans (mul_le_mul_of_nonneg_left (h₀.segment P l p w)
    (by positivity : 0 ≤ ((i:ℝ)+1)^Optimal.exponent))
  rw [← mul_assoc] at j
  exact lt_of_mul_lt_mul_right (d.trans_le j) (theta_nonneg _ _ _ _)
end Track
end Induced

end
end MandelbrotArea.Periods.Surgery
