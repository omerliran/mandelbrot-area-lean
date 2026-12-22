module

public import MandelbrotArea.FoldResidueDense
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Extension of separation to arbitrary pairs in the closed orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

public theorem closed_pairs (s : InfiniteReturns c) (h : Tail c k δ)
    (X : x ∈ orbitSet c) (Y : y ∈ orbitSet c) :
    δ*‖x‖^k ≤ ‖x+y‖ := by
  have F : IsClosed {z : ℂ | δ*‖z‖^k ≤ ‖z+y‖} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow k))
      (continuous_id.add continuous_const).norm
  refine closure_minimal ?_ F (dense_tail s 0 X)
  rintro _ ⟨i,_,rfl⟩
  have G : IsClosed {w : ℂ | δ*‖critical i c‖^k ≤ ‖critical i c+w‖} :=
    isClosed_le continuous_const (continuous_const.add continuous_id).norm
  refine closure_minimal ?_ G (dense_tail s (i+1) Y)
  rintro _ ⟨j,v,rfl⟩
  change i+1 ≤ j at v
  have a := all_lags s h (show 0 < j-i by omega) (start_mem c i)
  rw [OrbitFold.shift,Nat.add_sub_of_le (by omega)] at a
  exact a
end FoldResidue
end
end MandelbrotArea.Periods
