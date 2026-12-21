module

public import MandelbrotArea.SurgeryShadowOne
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
/-!
# A signed primitive and two finite sums control the transformed error
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Shadow

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}

@[expose] public def primitiveSum (G : ℕ → ℂ) (i : ℕ) := ∑ k ∈ Finset.range i, G k

@[expose] public def cost (G E : ℕ → ℂ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range i, (4*‖E k‖+‖G k‖^2/256)

public structure Bounds (G E : ℕ → ℂ) (n : ℕ) : Prop where
  signed : ∀ i ≤ n, ‖primitiveSum G i‖ ≤ 1
  square : ∑ i ∈ Finset.range n, ‖G i‖^2 ≤ 1
  errors : ∑ i ∈ Finset.range n, ‖E i‖ ≤ 1/1024

public lemma cost_nonneg (G E : ℕ → ℂ) (i : ℕ) : 0 ≤ cost G E i :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

public lemma Bounds.single (h : Bounds G E n) (l : i < n) :
    ‖G i‖ ≤ 1 ∧ ‖E i‖ ≤ 1/1024 := by
  have a := Finset.mem_range.mpr l
  have b : ‖G i‖^2 ≤ 1 := (Finset.single_le_sum
    (f:=fun j ↦ ‖G j‖^2) (fun _ _ ↦ sq_nonneg _) a).trans h.square
  exact ⟨by nlinarith only [b],(Finset.single_le_sum (f:=fun j ↦ ‖E j‖)
    (fun _ _ ↦ norm_nonneg _) a).trans h.errors⟩

public lemma Bounds.small (h : Bounds G E n) (l : i ≤ n) :
    cost G E i ≤ 1/128 := by
  have u : cost G E i ≤ cost G E n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
      (fun _ _ _ ↦ by positivity)
  refine u.trans ?_
  rw [cost,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  linarith only [h.square,h.errors]

public lemma decode (h : Bounds G E n) (l : i ≤ n)
    (f : ‖z‖ ≤ 1/4) (k : ‖straight (primitiveSum G i) z‖ ≤ 2*‖x‖+cost G E i)
    (e : ‖x‖ ≤ 1/32) : ‖z‖ ≤ 1/8 := by
  have b : ‖straight (primitiveSum G i) z‖ ≤ 9/128 := by
    linarith only [e,k,h.small l]
  linarith only [leave (h.signed i l) f b (by norm_num),f]
end Shadow

end
end MandelbrotArea.Periods.Surgery
