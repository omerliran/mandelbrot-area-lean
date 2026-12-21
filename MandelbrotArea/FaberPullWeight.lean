module

public import MandelbrotArea.FaberPullAlternative
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Summability with an extra inverse square of the critical distance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- The extra inverse square will be used when the terminal point is near zero. -/
@[expose] public def weight (c : ℂ) (j : ℕ) :=
  cost c j * (‖critical j c‖⁻¹)^2

public lemma weight_nonneg (c : ℂ) (j : ℕ) : 0 ≤ weight c j :=
  mul_nonneg (cost_nonneg _ _) (sq_nonneg _)

public lemma geometric_upper {b : ℝ} (a : 1 < b) (n : ℕ)
    (q : 1 ≤ n) (u : b^n ≤ ‖dyn c n‖)
    (m : 1 / ((n:ℝ)+1)^4 < ‖critical n c‖) :
    weight c n ≤ 4608 * ((n:ℝ)^10 * Real.sqrt b⁻¹ ^ n) := by
  have p := zero_lt_one.trans a
  have j : (1:ℝ) ≤ n := by exact_mod_cast q
  have l : ‖critical n c‖⁻¹ ≤ ((n:ℝ)+1)^4 := by
    simpa only [one_div,inv_inv] using inv_anti₀ (by positivity) m.le
  have r : Real.sqrt ‖(dyn c n)⁻¹‖ ≤ Real.sqrt b⁻¹ ^ n := by
    rw [norm_inv]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm n,pow_mul,
      Real.sq_sqrt (by positivity),inv_pow]
    exact inv_anti₀ (pow_pos p n) u
  rw [weight,cost]
  calc
    _ ≤ 2 * (3*(n:ℝ))^2 * Real.sqrt b⁻¹ ^ n * (((n:ℝ)+1)^4)^2 := by
      have e : (n:ℝ)+2 ≤ 3*(n:ℝ) := by linarith only [j]
      gcongr
    _ ≤ 2 * (3*(n:ℝ))^2 * Real.sqrt b⁻¹ ^ n * ((2*(n:ℝ))^4)^2 := by
      have e : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith only [j]
      gcongr
    _ = _ := by ring

public theorem weight_sum (a : Expanding c)
    (u : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ)+1)^4 < ‖critical n c‖) :
    Summable (weight c) := by
  obtain ⟨b,v,h⟩ := a
  have l : ‖Real.sqrt b⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_lt' one_pos,one_pow]
    exact inv_lt_one_of_one_lt₀ v
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_pow_mul_geometric_of_norm_lt_one 10 l).mul_left 4608) ?_
  filter_upwards [h,u,eventually_ge_atTop 1] with n e d i
  rw [Real.norm_of_nonneg (weight_nonneg _ _)]
  exact geometric_upper v n i e d
end
end MandelbrotArea.Faber.Pull
