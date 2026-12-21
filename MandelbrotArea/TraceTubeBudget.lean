module

public import MandelbrotArea.BackwardGap
public import MandelbrotArea.BackwardEntry
public import MandelbrotArea.CubicCenter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Derivative costs before and at a first entrance
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

/-- Orbits under consideration stay in the closed radius-three disk through the specified depth. -/
@[expose] public def Confined (c z : ℂ) (n : ℕ) :=
  ∀ i ≤ n, ‖(quad c)^[i] z‖ ≤ 3

public lemma start (e : Confined c z n) : ‖z‖ ≤ 3 := e 0 (Nat.zero_le _)

public lemma Confined.shorten (e : Confined c z N) (p : n ≤ N) : Confined c z n :=
  fun i l ↦ e i (l.trans p)

@[expose] public def budget (n : ℕ) : ℝ := 512*((n:ℝ)+1)^4

public lemma budget_mono (u : n ≤ N) : budget n ≤ budget N := by
  unfold budget
  gcongr

public lemma budget_one (n : ℕ) : 1 ≤ budget n := by
  exact (show 1 ≤ budget 0 by norm_num [budget]).trans (budget_mono (Nat.zero_le _))

public lemma budget_pos (n : ℕ) : 0 < budget n := one_pos.trans_le (budget_one n)

/-- Before a first small value there is only a quadratic loss in
the clearance, uniformly over all lengths and bounded orbits. -/
public theorem before (s : NoShort c n) (e : Confined c z n)
    (p : 0 < a) (b : a ≤ 1) (h : Clear c z n a) :
    a^2 ≤ budget n * ‖mulAt c z n‖ := by
  have u : a^2 ≤ 1 := pow_le_one₀ p.le b
  have w := budget_one n
  rcases n.eq_zero_or_pos with rfl|l
  · simpa [mulAt,orbit] using u.trans w
  let D := ‖mulAt c z n‖
  by_cases d : 1 ≤ 4*‖z‖*D
  · have v : 12 ≤ budget n := (show 12 ≤ budget 0 by norm_num [budget]).trans
      (budget_mono (Nat.zero_le _))
    exact u.trans (d.trans (mul_le_mul_of_nonneg_right
      (by linarith only [start e,v]) (norm_nonneg _)))
  have S := account_bound (regular s) l (h.pos p)
  have r : shell ((quad c)^[n] z) (4*‖z‖*D) ≤ 48*D := by
    unfold shell
    have y := e n le_rfl
    have M := (not_le.mp d).le
    exact (mul_le_mul (show 4*‖z‖*D ≤ 12*D from mul_le_mul_of_nonneg_right
        (by linarith only [start e]) (norm_nonneg _))
      (show ‖(quad c)^[n] z‖ + 4*‖z‖*D ≤ 4 by linarith) (by unfold D;positivity)
      (by unfold D;positivity)).trans_eq (by ring)
  have g : account c z n ≤ 8*((n:ℝ)+1)^4/a^2 :=
    (h.account p).trans (by gcongr; linarith only [s.mass])
  have M := S.trans (mul_le_mul r g (account_nonneg ..) (by unfold D; positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at M
  change _ ≤ 512*((n:ℝ)+1)^4 * D
  linarith only [M,show 0 ≤ ((n:ℝ)+1)^4*D by unfold D; positivity]

public theorem hit (s : NoShort c n) (e : Confined c z n)
    (p : 0 < a) (h : Clear c z n a) (l : 0 < n)
    (g : ‖(quad c)^[n] z‖ ≤ a) :
    a ≤ budget n * ‖mulAt c z n‖ := by
  refine (entry_derivative h p l g (regular s)).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have d := mul_le_mul_of_nonneg_right s.mass (norm_nonneg z)
  unfold budget
  linarith only [d,mul_le_mul_of_nonneg_left (start e)
    (by positivity : 0 ≤ ((n:ℝ)+1)^4),show 0 ≤ ((n:ℝ)+1)^4 by positivity]
end Tube

end
end MandelbrotArea.Periods.Backward
