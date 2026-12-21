module

public import MandelbrotArea.SurgerySparseTiles
public import MandelbrotArea.TraceRotations
public import MandelbrotArea.SurgeryRootFloorLogarithm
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
# Absolute coefficient bounds for a rotation multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase

variable {c t x y z w : ℂ} {n i j k m q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


@[expose] public def convolveRows (a b : ℕ → ℂ) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), a k * b (n-k)

@[expose] public def size (a : ℕ → ℂ) := ∑' i, ‖a i‖

public lemma size_nonneg (a : ℕ → ℂ) : 0 ≤ size a := tsum_nonneg fun _ ↦ norm_nonneg _

public lemma convolve_sum (h : Summable a) (g : Summable b) :
    Summable (convolveRows a b) :=
  (summable_norm_sum_mul_range_of_summable_norm h.norm g.norm).of_norm

public lemma convolve_size (h : Summable a) (g : Summable b) :
    size (convolveRows a b) ≤ size a * size b := by
  have s := (convolve_sum h g).norm
  have l := summable_sum_mul_range_of_summable_norm' h.norm.norm h.norm g.norm.norm g.norm
  unfold size
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h.norm.norm g.norm.norm]
  apply s.tsum_le_tsum _ l
  intro n
  simp only [convolveRows,← norm_mul]
  exact norm_sum_le _ _

public lemma radial (h : Summable a) (p : ‖z‖ ≤ 1) :
    Summable (fun i ↦ z^i*a i) := by
  apply Summable.of_norm_bounded h.norm
  intro i
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) p)

public lemma convolve_value (h : Summable a) (g : Summable b) (p : ‖z‖ ≤ 1) :
    analyticSum (convolveRows a b) z = analyticSum a z * analyticSum b z := by
  unfold analyticSum
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (radial h p).norm (radial g p).norm]
  apply tsum_congr
  intro n
  rw [convolveRows,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i v ↦ ?_
  have j := Nat.le_of_lt_succ (Finset.mem_range.mp v)
  rw [show z^n = z^i*z^(n-i) by rw [← pow_add,Nat.add_sub_of_le j]]
  ring
end Phase

end
end MandelbrotArea.Periods.Susceptibility
