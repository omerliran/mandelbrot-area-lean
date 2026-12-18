module

public import MandelbrotArea.RadialSumCharacters
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# A closed Gram matrix for sampling polynomial derivatives at every root angle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

public lemma unit_pair (w : Turn) (i : ℕ) : w.val^i * conj (w.val^i) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,unit_norm,one_pow,one_pow,
    Complex.ofReal_one]

@[expose] public def gram (i j : ℕ) := harmonic (i-j+(j-i))

public lemma pair_moment_le (h : j ≤ i) :
    HasSum (fun w : Turn ↦ (weight w : ℂ)*(w.val^i * conj (w.val^j)))
      (gram i j : ℂ) := by
  rw [gram,Nat.sub_eq_zero_of_le h,add_zero]
  refine (characters (i-j)).congr_fun fun w ↦ ?_
  rw [show w.val^i = w.val^(i-j)*w.val^j by rw [← pow_add,Nat.sub_add_cancel h],
    mul_assoc _ (w.val^j),unit_pair,mul_one]

public lemma pair_moment (i j : ℕ) :
    HasSum (fun w : Turn ↦ (weight w : ℂ)*(w.val^i * conj (w.val^j)))
      (gram i j : ℂ) := by
  rcases le_total j i with h|h
  · exact pair_moment_le h
  have e : HasSum
      (fun w : Turn ↦ conj ((weight w : ℂ)*(w.val^j * conj (w.val^i)))) (gram i j : ℂ) := by
    rw [Complex.hasSum_conj,Complex.conj_ofReal,show gram i j = gram j i by
      rw [gram,gram,Nat.add_comm]]
    exact pair_moment_le h
  exact e.congr_fun fun w ↦ by simp [mul_comm]

@[expose] public def cell (a : ℕ → ℂ) (i j : ℕ) :=
  gram i j * (a i * conj (a j)).re

@[expose] public def sampleCell (a : ℕ → ℂ) (i j : ℕ) (w : Turn) :=
  weight w * ((a i * w.val^i)*conj (a j * w.val^j)).re

public lemma cell_sum (a : ℕ → ℂ) (i j : ℕ) : HasSum (sampleCell a i j) (cell a i j) := by
  have e := Complex.hasSum_re ((pair_moment i j).mul_right (a i * conj (a j)))
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  refine e.congr_fun fun w ↦ ?_
  rw [sampleCell,map_mul,mul_assoc (weight w : ℂ),Complex.mul_re (weight w : ℂ),
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  congr 2
  rw [map_pow]
  ring

@[expose] public def poly (a : ℕ → ℂ) (n : ℕ) (w : ℂ) :=
  ∑ i ∈ Finset.range n, a i * w^i

@[expose] public def value (a : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cell a i j

public theorem polynomial_sum (a : ℕ → ℂ) (n : ℕ) :
    HasSum (fun w : Turn ↦ weight w * ‖poly a n w.val‖^2) (value a n) := by
  have e : HasSum (fun w ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, sampleCell a i j w)
      (value a n) :=
    hasSum_sum (fun i _ ↦ hasSum_sum fun j _ ↦ cell_sum a i j)
  refine e.congr_fun fun w ↦ ?_
  have t (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [t,poly,map_sum,Finset.sum_mul_sum]
  simp_rw [Complex.re_sum,Finset.mul_sum,sampleCell]

end Affine

end
end MandelbrotArea.Periods.RadialSum
