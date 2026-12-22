module

public import MandelbrotArea.DistortionGain
public import MandelbrotArea.RamifiedExact
public import MandelbrotArea.Rate
public import MandelbrotArea.SurgeryIsolatedInfinite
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
# Natural parameter disks through a finite horizon
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

/-- Distance to the first parameter escaping the disk of radius three
by the indicated horizon. -/
@[expose] public def forbidden (n : ℕ) := {z : ℂ | ∃ i ≤ n, 3 < ‖critical i z‖}
@[expose] public def size (n : ℕ) (c : ℂ) := infDist c (forbidden n)

public lemma outside (n : ℕ) : (4:ℂ) ∈ forbidden n := by
  exact ⟨0,Nat.zero_le _,by norm_num [critical]⟩

public lemma size_nonneg (n : ℕ) (c : ℂ) : 0 ≤ size n c := infDist_nonneg

public lemma compare (n : ℕ) (x y : ℂ) : size n x ≤ size n y + dist x y := by
  rw [← sub_le_iff_le_add]
  apply (le_infDist ⟨4,outside n⟩).mpr
  intro z h
  have b : size n x ≤ dist x z := infDist_le_dist_of_mem h
  linarith only [b,dist_triangle x y z]

public lemma size_mono (b : m ≤ n) (x : ℂ) : size n x ≤ size m x := by
  apply (le_infDist ⟨4,outside m⟩).mpr
  rintro z ⟨i,l,k⟩
  exact infDist_le_dist_of_mem (show z ∈ forbidden n from ⟨i,l.trans b,k⟩)

public lemma size_upper (h : x ∈ M) (n : ℕ) : size n x ≤ 6 := by
  apply (infDist_le_dist_of_mem (x:=x) (outside n)).trans
  rw [dist_eq_norm]
  apply (norm_sub_le ..).trans
  have a : ‖x‖ ≤ 2 := critical_bound h 0
  norm_num
  linarith

public theorem includes (v : ∀ i ≤ n, ∀ z ∈ ball x R, ‖critical i z‖ ≤ 3) :
    R ≤ size n x := by
  apply (le_infDist ⟨4,outside n⟩).mpr
  rintro y ⟨i,t,w⟩
  rw [dist_comm]
  exact le_of_not_gt fun e ↦ w.not_ge (v i t _ (mem_ball.mpr e))

public theorem bounded (h : dist y x < size n x) (i : ℕ) (t : i ≤ n) :
    ‖critical i y‖ ≤ 3 := by
  by_contra! e
  rw [dist_comm] at h
  exact h.not_ge (infDist_le_dist_of_mem (show y ∈ forbidden n from ⟨i,t,e⟩))
end Window
end
end MandelbrotArea.Periods
