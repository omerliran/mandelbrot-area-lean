module

public import MandelbrotArea.SparsePoleLower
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

/-!
# Comparing parameter and spatial derivatives using a sparse cluster
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparsePole
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward Pushforward.Rings Renorm.Recurrence
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}

public lemma error_identity (s : InfiniteReturns c) (n : ℕ) :
    Rings.error c n * ‖dyn c n‖ = ‖deriv (critical n) c‖ + 1 := by
  have z : signed n (invDyn c) = deriv (critical n) c / dyn c n :=
    (derivative_ratio s.nonzero n).symm
  have q := norm_ne_zero_iff.mpr (s.nonzero n)
  rw [Rings.error,z,norm_div,invDyn,norm_inv,add_mul,div_mul_cancel₀ _ q,inv_mul_cancel₀ q]

public lemma frame_estimate (s : InfiniteReturns c) (p : 0 < k) (v : 0 < r)
    (d : 6 ≤ ‖dyn c (n+1)‖ * r) (q : Clear c n k r) (l : R ≤ 1)
    (u : 6*(k:ℝ)^3*r ≤ R) (w : 4 * weights c (n+1) ≤ (2:ℝ)^k)
    (a : ∑ j ∈ close c n R, ‖invDyn c (j+1)‖ ≤ 1/8) :
    r ≤ 2^27*k*((n:ℝ)+1)^2*Rings.error c (n+1) := by
  obtain ⟨x,h,j⟩ := Rings.nodes s (Nat.succ_pos n) v d
    (show 2*(k:ℝ)^3*r ≤ 1 by linarith only [u,l]) (n+1)
  have g := mul_le_mul_of_nonneg_left ((lower h p q u w a).trans (norm_sum_le _ _)) v.le
  rw [Finset.mul_sum] at g
  have f := g.trans (Finset.sum_le_sum (g:=fun _ ↦
      2^26*((n:ℝ)+1)^2*Rings.error c (n+1)) (by
    intro i o
    have z := j i o
    rw [Nat.cast_succ] at z
    rw [norm_mul]
    linarith only [z,mul_le_mul_of_nonneg_right (h.stable o)
      (show 0 ≤ r * ‖(x i-c)*Rings.transform c (n+1) (x i)‖ by positivity)]))
  rw [Finset.sum_const,nsmul_eq_mul,
    show (Rings.indices k).card = k by simp [Rings.indices]] at f
  linarith only [f]
end SparsePole
end
end MandelbrotArea.Periods
