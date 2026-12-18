module

public import MandelbrotArea.SurgeryCompanionSum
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
# A logarithmic allowance for every complete period and its companions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Companion

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α : ℝ}


@[expose] public def atScale (c : ℂ) (C : ℝ) (n : ℕ) (H : ↑components) (R A B : ℝ) :=
  Real.log C + Layer.remainder c C n R H (core H A) ≤
    times n H * (1 + copies H A) * (Real.log (times n H) + B)

public theorem contact (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (b : 1 ≤ C) (l : Low c C n) (a : 1 ≤ A) (p : 0 ≤ B)
    (t : dist c (central H).val ≤ R) (v : atScale c C n H R A B) :
    dist c (central H).val * jac H ≤ A * Real.exp B * times n H := by
  have k := times_one h.1
  have y := one_pos.trans_le k
  have q := one_pos.trans_le a
  rcases le_total (dist c (central H).val * jac H) A with w|w
  · exact w.trans ((le_mul_of_one_le_right q.le (Real.one_le_exp p)).trans
      (le_mul_of_one_le_right (by positivity) k))
  have e := (bound s h b l a t w).trans v
  have f := le_of_mul_le_mul_left e (mul_pos y (add_pos_of_pos_of_nonneg
    one_pos (copies_nonneg H A)))
  rw [← Real.log_le_log_iff (mul_pos (center_dist_pos s _) (jac_pos _)) (by positivity),
    Real.log_mul (by positivity) y.ne',Real.log_mul q.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only [f]

public theorem coverage (s : c ∉ attracting) (b : 1 ≤ C) (a : 1 ≤ A) (p : 0 ≤ B)
    (e : ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Cluster.Nearest c n H ∧
      ∃ R, dist c (central H).val ≤ R ∧ atScale c C n H R A B) : Ample c := by
  apply Parabola.coverage s (mul_pos (one_pos.trans_le a) (Real.exp_pos B))
  apply e.mono
  rintro n ⟨l,H,h,R,t,v⟩
  exact ⟨H,h,contact s h b l a p t v⟩

public theorem obstruction (s : c ∉ attracting) (b : 1 ≤ C) (a : 1 ≤ A) (p : 0 ≤ B)
    (f : ¬Ample c) :
    ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
      ∀ R, dist c (central H).val ≤ R → ¬atScale c C n H R A B := by
  by_contra! h
  exact f (coverage s b a p h)

end Companion

end
end MandelbrotArea.Periods.Surgery
