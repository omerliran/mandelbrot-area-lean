module

public import MandelbrotArea.ParameterWindowCount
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

/-!
# Counting overlapping disks at their own local radii
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

@[expose] public def disk (n : ℕ) (H : ↑components) := ball (mark H) (size n (mark H)/8)
@[expose] public def family (n : ℕ) := (Ramified.finite n).toFinset

public lemma family_iff : H ∈ family n ↔ period H ≤ n := Set.Finite.mem_toFinset _

public lemma contained (n : ℕ) (H : ↑components) : disk n H ⊆ ball (0:ℂ) 3 := by
  intro x t
  have b : ‖mark H‖ ≤ 2 := critical_bound (member H) 0
  rw [← dist_zero_right] at b
  rw [mem_ball]
  linarith only [mem_ball.mp t,b,size_upper (member H) n,dist_triangle x (mark H) 0]

public lemma interior (e : x ∈ disk n H) :
    dist (mark H) x < size n x / 5 := by
  have h : dist x (mark H) < size n (mark H)/8 := e
  rw [dist_comm] at h
  linarith only [h,compare n (mark H) x,dist_nonneg (x:=mark H) (y:=x)]

public theorem overlap (n : ℕ) (x : ℂ) :
    ((family n).filter (fun H ↦ x ∈ disk n H)).card ≤ 3*n+2 := by
  by_cases e : 0 < size n x/5
  · apply count (x:=x) e (by linarith only)
    · intro H h
      exact interior (Finset.mem_filter.mp h).2
    exact fun H t ↦ family_iff.mp (Finset.mem_filter.mp t).1
  rw [Finset.filter_false_of_mem (fun H _ h ↦ e (dist_nonneg.trans_lt (interior h))),
    Finset.card_empty]
  omega
end Window
end
end MandelbrotArea.Periods
