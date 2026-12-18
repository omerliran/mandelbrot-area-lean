module

public import MandelbrotArea.CubicDeflation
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparison with multiplicity by an analytic root

All powers of a small disk radius below are exact. Taking a root
removes the dependence of the Harnack cost on the order of vanishing.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

public theorem root_comparison (p : 0 < R) (b : 0 < B) (a : 1 < A) (e : 0 < k)
    (u : AnalyticOnNhd ℂ f (ball c R)) (h : ∀ x ∈ ball c R, 1 ≤ B^k * ‖f x‖)
    (v : B^k * ‖f c‖ ≤ A^k) (m : z ∈ ball c R)
    (t : 2 * Real.log A * dist c z ≤ R-dist c z) :
    ‖f z‖ ≤ Real.exp 1 ^ k * ‖f c‖ := by
  have l (x) (d : x ∈ ball c R) : 0 < ‖f x‖ :=
    pos_of_mul_pos_right (one_pos.trans_le (h x d)) (by positivity)
  obtain ⟨g,j,_,q⟩ := u.exists_root (fun x d ↦ norm_pos_iff.mp (l x d)) e.ne'
  have w : c ∈ ball c R := mem_ball_self p
  have r (x) (d : x ∈ ball c R) : 1 ≤ B * ‖g x‖ := by
    have z := h x d
    rw [q _ d,norm_pow,← mul_pow] at z
    exact le_of_pow_le_pow_left₀ e.ne' (by positivity) (by rwa [one_pow])
  rw [q _ w,norm_pow,← mul_pow] at v
  have y := compare_modulus p b a j r
    (le_of_pow_le_pow_left₀ e.ne' (one_pos.trans a).le v) m t
  rw [q _ w,q _ m,norm_pow,norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) y _

@[expose] public def spread (C : ℝ) (n : ℕ) := 16 * ((n:ℝ)+1)^3 * C

public lemma spread_one (j : 1 ≤ C) (n : ℕ) : 1 < spread C n := by
  have w : 1 ≤ ((n:ℝ)+1)^3 := one_le_pow₀ (by simp)
  unfold spread
  linarith only [one_le_mul_of_one_le_of_one_le w j]

@[expose] public def scaleFactor (C : ℝ) (n : ℕ) := factor (spread C n)

public lemma scale_large (j : 1 ≤ C) (n : ℕ) : 16 ≤ scaleFactor C n := by
  unfold scaleFactor factor
  linarith [Real.log_nonneg (spread_one j n).le]

public lemma scale_pos (j : 1 ≤ C) (n : ℕ) : 1 < scaleFactor C n :=
  factor_large (spread_one j _).le

public lemma shorter_price (j : 1 ≤ C) (l : i ≤ n) :
    2 * ((i:ℝ)+1)^3 * C ≤ spread C n := by
  have w : (i:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.add_le_add_right l 1
  apply mul_le_mul_of_nonneg_right _ (one_pos.trans_le j).le
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) w _)
    (by positivity) (by norm_num)

public lemma scale_cost (j : 1 ≤ C) (n : ℕ) :
    2 * Real.log (spread C n) ≤ scaleFactor C n - 2 := by
  unfold scaleFactor factor
  linarith only [Real.log_nonneg (spread_one j n).le]

end
end MandelbrotArea.Periods.Renorm.Visits
