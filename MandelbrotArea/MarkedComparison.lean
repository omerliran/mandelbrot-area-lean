module

public import MandelbrotArea.MarkedUpper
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
# Comparing a parameter disk and the square of the distance to a rival center
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

public lemma small_case (u : 0 ≤ d) (h : 1 ≤ d * (4*M))
    (f : D*M ≤ 2) : D ≤ 10^250 * d^2 * M := by
  have b : 0 < 4*M := pos_of_mul_pos_right (one_pos.trans_le h) u
  have j : 0 < M := by linarith only [b]
  apply le_of_mul_le_mul_right _ j
  linarith only [one_le_pow₀ h (n:=2),f,sq_nonneg (d*M)]

public lemma small_log (p : 0 < D) (u : 0 ≤ d) (o : 0 < M) (s : 2 ≤ D*M)
    (b : 10^250 * d^2 * M < D) :
    10^120*d < D ∧ 4 * Real.log (Route.factor 1 2 * (8 * D * M)) * d ≤ D := by
  have f := mul_lt_mul_of_pos_right b p
  have t := mul_nonneg (mul_nonneg p.le o.le) (sq_nonneg d)
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 p.le
    linarith only [f,t,mul_le_mul_of_nonneg_right s (sq_nonneg d)]
  let U := Route.factor 1 2 * (8 * D * M)
  have j : 0 < U := mul_pos (one_pos.trans_le budget.1) (by positivity)
  have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos j)
  rw [Real.log_sqrt j.le] at e
  have a : 4 * Real.log U * d ≤ 8 * Real.sqrt U * d :=
    mul_le_mul_of_nonneg_right (by linarith only [e]) u
  refine a.trans (le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) p.le ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt j.le]
  unfold U
  linarith only [f,t,mul_le_mul_of_nonneg_right budget.2 t]

public theorem comparison (p : 0 < D) (o : 0 < ‖centerDerivative a n‖)
    (k : Route.Site c a g n D 1 2) (b : g a = a)
    (s : 2 ≤ D * ‖centerDerivative a n‖) (y : x ≠ a) (l : i ≤ n) (e : critical i x = 0) :
    D ≤ 10^250 * dist x a ^2 * ‖centerDerivative a n‖ := by
  by_contra! d
  obtain ⟨m,r⟩ := small_log p dist_nonneg o s d
  have h := Route.based p k.unit k.pull (a:=a) (by rw [dist_self]; positivity) b
  have z := encounter h (show D ≤ _ by linarith only [p,Route.margin p]) m y l e
  have j := upper k b s (by linarith only [m,p]) r
  linarith only [d,z,mul_le_mul_of_nonneg_left j (dist_nonneg (x:=x) (y:=a)),
    mul_nonneg (sq_nonneg (dist x a)) o.le]

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
