module

public import MandelbrotArea.SurgeryRotationLoss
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
# Parseval after grouping by return labels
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


@[expose] public def part (a : ℕ → ℂ) (n q j : ℕ) :=
  ∑ i ∈ Finset.range (n+1) with i%q = j, a i

public lemma group (p : 0 < q) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range (n+1) with i%q=j, f i =
    ∑ i ∈ Finset.range (n+1), f i := by
  rw [Finset.sum_fiberwise_eq_sum_filter,Finset.filter_true_of_mem
    (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ p))]

public lemma combine (p : 0 < q) (b : IsPrimitiveRoot t q) (a : ℕ → ℂ) (n k : ℕ) :
    (∑ i ∈ Finset.range (n+1), (t^k)^i * a i) =
    ∑ j ∈ Finset.range q, part a n q j * (t^k)^j := by
  unfold part
  have e := Finset.sum_fiberwise_eq_sum_filter (Finset.range (n+1)) (Finset.range q)
    (fun i ↦ i%q) (fun i ↦ (t^k)^i * a i)
  rw [Finset.filter_true_of_mem (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ p))] at e
  rw [← e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i u ↦ ?_
  have h := (Finset.mem_filter.mp u).2
  rw [← h,pow_right_comm t k i,pow_right_comm t k (i%q),b.eq_orderOf,pow_mod_orderOf,mul_comm]

public lemma energy (p : 0 < q) (b : IsPrimitiveRoot t q) (c : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range q, ‖twisted c (t^k) (n+1)‖^2) =
    q * ∑ j ∈ Finset.range q, ‖part (fun i ↦ (dyn c i)⁻¹) n q j‖^2 := by
  have a (k) := combine p b (fun i ↦ (dyn c i)⁻¹) n k
  simp only [twisted,weightedTerm,a,parseval b]
end Phase

end
end MandelbrotArea.Periods.Susceptibility
