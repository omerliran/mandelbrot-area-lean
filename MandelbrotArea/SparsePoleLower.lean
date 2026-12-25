module

public import MandelbrotArea.SparsePoleResidual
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
# Interpolation with a controlled total mass of the innermost poles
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

public lemma close_mono (d : r ≤ R) : close c n r ⊆ close c n R :=
  fun _ g ↦ mem_close.mpr ⟨(mem_close.mp g).1,(mem_close.mp g).2.trans d⟩

public lemma relative (p : 0 < k) (a : 0 < r) (u : 6*(k:ℝ)^3*r ≤ R) :
    r/(2*(k:ℝ)) ≤ R := by
  have v : (1:ℝ) ≤ k := by exact_mod_cast p
  have w : 1 ≤ 6*(k:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ v)
  exact (div_le_self a.le (by linarith : 1 ≤ 2*(k:ℝ))).trans
    ((le_mul_of_one_le_left a.le w).trans u)

public theorem lower (h : Frame c k r v) (p : 0 < k) (q : Clear c n k r)
    (u : 6*(k:ℝ)^3*r ≤ R) (w : 4 * weights c (n+1) ≤ (2:ℝ)^k)
    (a : ∑ j ∈ close c n R, ‖invDyn c (j+1)‖ ≤ 1/8) :
    1/2 ≤ ‖∑ i ∈ Rings.indices k, Rings.coeff (Rings.indices k) v c i *
        ((v i-c)*Rings.transform c (n+1) (v i))‖ := by
  have e : weights c (n+1) * (1/2:ℝ)^k ≤ 1/4 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [w]
  have f := (Finset.sum_le_sum_of_subset_of_nonneg (close_mono (relative p h.pos u))
    (fun _ _ _ ↦ norm_nonneg _)).trans a
  have d := residual h p q
  generalize (∑ i ∈ Rings.indices k, Rings.coeff (Rings.indices k) v c i *
      ((v i-c)*Rings.transform c (n+1) (v i))) = X at *
  have j := norm_sub_norm_le (1:ℂ) X
  rw [norm_one,norm_sub_rev] at j
  linarith only [d,j,e,f]
end SparsePole
end
end MandelbrotArea.Periods
