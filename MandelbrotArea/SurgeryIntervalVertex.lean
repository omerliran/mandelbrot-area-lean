module

public import MandelbrotArea.SurgeryIntervalTilt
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# One bound for every shift and an endpoint cost for short shifts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


public theorem shifted_le (c : ℂ) (h : Separate (n+1) F) (j : ℕ) :
    ‖shifted c F j‖ ≤ Renorm.weights c n := by
  apply (norm_sum_le _ _).trans
  have l : Monotone (fun i ↦ Intervals.length c (i-j)) :=
    fun _ _ y ↦ cumulative c (Nat.sub_le_sub_right y _)
  refine (disjoint_sum h l ?_).trans ?_
  · intro x y
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (direction_norm _)).trans
    exact increment_bound c (Nat.sub_le_sub_right (h.bounds _ y).1.le _)
  rw [Nat.zero_sub,show Intervals.length c 0 = 0 by simp [Intervals.length],sub_zero]
  exact cumulative c (Nat.sub_le _ _)

public lemma backward (s : InfiniteReturns c) (i : ℕ) :
    endpoint c i ≤ 4 * endpoint c (i+1) := by
  cases i with
  | zero =>
    rw [endpoint]
    exact mul_nonneg (by norm_num) (endpoint_nonnegative ..)
  | succ i =>
    rw [endpoint,endpoint,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _)),
      dyn_succ,norm_mul,mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (s.nonzero _)),
      mul_one,norm_mul,Complex.norm_two]
    linarith [critical_bound s.exceptional_mem.1 i]

public lemma vertex (s : InfiniteReturns c) (i j : ℕ) :
    ‖partialSum c (i-j) - partialSum c i‖ ≤ 5^j * endpoint c i := by
  induction j generalizing i with
  | zero => simp [endpoint_nonnegative]
  | succ j ih =>
    cases i with
    | zero => simp [endpoint]
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub,partialSum_step,← sub_sub]
      apply (norm_sub_le _ _).trans
      rw [norm_inv,pow_succ]
      have v := endpoint_nonnegative c (i+1)
      have a := mul_le_mul_of_nonneg_left (backward s i) (show 0 ≤ (5:ℝ)^j by positivity)
      have b := le_mul_of_one_le_left v (one_le_pow₀ (show 1 ≤ (5:ℝ) by norm_num) (n:=j))
      change _ + endpoint c (i+1) ≤ _
      linarith only [ih i,a,b]
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
