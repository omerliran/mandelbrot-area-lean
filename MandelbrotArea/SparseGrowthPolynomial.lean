module

public import MandelbrotArea.SparseGrowthAlgebra
import Mathlib.Tactic.TFAE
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The cost of interpolation has negligible logarithm
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparseGrowth
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward.Rings Renorm.Recurrence SparsePole Surgery.RootFloor
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}
variable {h N : ℕ} {D W E : ℝ} {f₀ : ℕ → ℝ}

public theorem slow_linear : Slow (fun n : ℕ ↦ (n:ℝ)+1) := by
  refine ⟨fun _ ↦ by positivity,fun ε p ↦ ?_⟩
  filter_upwards [Loss.correction.eventually (gt_mem_nhds p),eventually_gt_atTop 0] with n t u
  change Real.log ((n:ℝ)+1) / √n < ε at t
  exact (Real.log_le_iff_le_exp (by positivity)).mp
    ((div_lt_iff₀ (by positivity)).mp t).le

public lemma slow_nat : Slow (fun n : ℕ ↦ (n:ℝ)) :=
  slow_linear.mono (fun _ ↦ by positivity) (Eventually.of_forall fun _ ↦ by simp)

public lemma slow_depth : Slow (fun n ↦ (Pushforward.Rings.depth (n+1):ℝ)+1) := by
  have h := (slow_linear.mul (slow_const (by norm_num : (0:ℝ) ≤ 4))).add
    (slow_const (by norm_num : (0:ℝ) ≤ 2))
  refine h.mono (fun _ ↦ by positivity) (Eventually.of_forall fun n ↦ ?_)
  have g : Nat.clog 2 (n+1) ≤ n+1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  simp only [Pushforward.Rings.depth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith only [show (Nat.clog 2 (n+1) : ℝ) ≤ (n:ℝ)+1 by exact_mod_cast g]

public theorem slow_toll (b : ℕ) : Slow (toll b) :=
  (((slow_const (by norm_num : (0:ℝ) ≤ 12)).mul (slow_depth.pow 4)).pow (b+1)).mul
    (((slow_const (by positivity : (0:ℝ) ≤ 2^27)).mul slow_depth).mul (slow_nat.pow 2))
end SparseGrowth
end
end MandelbrotArea.Periods
