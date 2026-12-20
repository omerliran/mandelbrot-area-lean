module

public import MandelbrotArea.SurgeryRootFloorPeak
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

/-!
# Subexponential approach to centers and wandering components
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
open Renorm.Envelope.DiameterGrowth

/-- A bound by a geometric sequence with ratio L for the dynamical
derivatives forces a divergent rescaled distance at every ratio
strictly greater than L². -/
public theorem escape_distance (s : c ∉ attracting) (l : 1 ≤ L)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ i, ‖dyn c i‖ ≤ C*L^i) (p : L^2 < A) :
    Tendsto (fun n : ℕ ↦ A^n*proximity c n) atTop atTop := by
  obtain ⟨K,t,F⟩ := peak
  obtain ⟨C,u,H⟩ := h
  have v := one_pos.trans_le t
  have q := one_pos.trans_le l
  have a := (by positivity : 0 < L^2).trans p
  apply Filter.tendsto_atTop.2
  intro b
  let B := max 1 b
  have o : 0 < B := one_pos.trans_le (le_max_left 1 b)
  have U := (tendsto_pow_const_mul_const_pow_of_lt_one 8 (by positivity : 0 ≤ L^2/A)
    ((div_lt_one a).mpr p)).const_mul (K * 3^8 * C^2 * B)
  rw [mul_zero] at U
  filter_upwards [U.eventually (gt_mem_nhds one_pos),eventually_ge_atTop 1] with n M N
  have i : 1 ≤ (n:ℝ) := by exact_mod_cast N
  have E : ∀ j ≤ n, ‖dyn c j‖ ≤ C*L^n := fun j e ↦
    (H _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l e) u.le)
  have D := (proximity_pos s n).le
  change K*3^8*C^2*B*((n:ℝ)^8*(L^2/A)^n) < 1 at M
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < A^n)] at M
  change b ≤ A^n*proximity c n
  refine (le_max_right 1 b).trans ?_
  by_contra! r
  have g : (n:ℝ)+2 ≤ 3*n := by linarith only [i]
  have d : 1 ≤ K*(3*(n:ℝ))^8 * (C*L^n)^2 * proximity c n :=
    (F s E).trans (by gcongr)
  rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm n 2,pow_mul] at d
  apply M.not_ge
  linarith only [mul_le_mul_of_nonneg_right d (show 0 ≤ A^n by positivity),
    mul_le_mul_of_nonneg_left r.le
      (show 0 ≤ K*3^8*C^2*((n:ℝ)^8*(L^2)^n) by positivity)]

public theorem countable_distance (s : InfiniteReturns c)
    (e : ∀ t : ℝ, 0 < t → (wanderingComponents c t).Countable) (p : 1 < A) :
    Tendsto (fun n : ℕ ↦ A^n*proximity c n) atTop atTop := by
  have v : 1 < √A := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) p
  obtain ⟨L,l,h⟩ := exists_between v
  refine escape_distance s.exceptional_mem.2 l.le (countable_slow s e l) ?_
  rw [← Real.sq_sqrt (show 0 ≤ A by linarith only [p])]
  exact pow_lt_pow_left₀ h (zero_le_one.trans l.le) (by norm_num)

end
end MandelbrotArea.Periods.Surgery.RootFloor
