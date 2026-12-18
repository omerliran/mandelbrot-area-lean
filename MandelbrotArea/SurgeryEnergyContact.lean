module

public import MandelbrotArea.SurgeryEnergyRow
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
# Angular moment contact for any selected centers through a derivative record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}


@[expose] public def bill (c : ℂ) (C : ℝ) (n : ℕ) (R D α : ℝ) (J : Finset (↑components))
    (A : ℝ) :=
  ∑ H ∈ J, times n H * (price c C n R D α J H - A * times n H)

@[expose] public def saving (c : ℂ) (n : ℕ) (D α : ℝ) (J : Finset (↑components))
    (S : Finset ℕ) :=
  ∑ i ∈ S, α^i / i * ‖moment J (times n) (coordinate c D) i‖^2

public theorem contact (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n) (b : D ≤ R)
    (p : 0 < α) (q : α < 1) (v : J ⊆ Circuit.near c n D) (y : J.Nonempty)
    (e : bill c C n R D α J A ≤ totalKernel J (times n) (coordinate c D) α) :
    ∃ H ∈ J, dist c (central H).val * jac H ≤ C * Real.exp A := by
  by_contra! h
  rw [← row_sum] at e
  apply e.not_gt
  apply Finset.sum_lt_sum_of_nonempty y
  intro H w
  have k := times_one (Circuit.mem_near.mp (v w)).1
  have l := Real.log_lt_log (mul_pos (one_pos.trans_le a) (Real.exp_pos _)) (h H w)
  rw [Real.log_mul (one_pos.trans_le a).ne' (Real.exp_pos _).ne',Real.log_exp] at l
  have u := one_pos.trans_le k
  apply mul_lt_mul_of_pos_left _ u
  linarith only [response s a m b p q v w,mul_lt_mul_of_pos_left l u,
    le_mul_of_one_le_left (Real.log_nonneg a) k]

public theorem moment_contact (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n) (b : D ≤ R)
    (p : 0 < α) (q : α < 1) (v : J ⊆ Circuit.near c n D) (y : J.Nonempty) (S : Finset ℕ)
    (e : bill c C n R D α J A ≤ saving c n D α J S) :
    ∃ H ∈ J, dist c (central H).val * jac H ≤ C * Real.exp A := by
  apply contact s a m b p q v y (e.trans (moments (times n) p.le q _ S))
  intro H h
  have k := (Circuit.mem_near.mp (v h)).2
  exact unit ((center_dist_pos s H).trans_le k) k

public theorem chart (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n) (b : D ≤ R)
    (p : 0 < α) (q : α < 1) (v : J ⊆ Circuit.near c n D) (y : J.Nonempty) (S : Finset ℕ)
    (e : bill c C n R D α J A ≤ saving c n D α J S) :
    ∃ H ∈ J, Distortion.Chart c H (1/(4*(C*Real.exp A))) (16*π) := by
  obtain ⟨H,h,t⟩ := moment_contact s a m b p q v y S e
  exact ⟨H,h,chart_at_center s (mul_pos (one_pos.trans_le a) (Real.exp_pos _)) t⟩

end Energy

end
end MandelbrotArea.Periods.Surgery
