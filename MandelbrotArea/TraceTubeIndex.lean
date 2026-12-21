module

public import MandelbrotArea.TraceTubePiece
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# One finite set of stopping labels for all parameters and tube centers
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

public abbrev Slot (h : ℕ) := Option (Fin (depth h) × Fin 128)

@[expose] public def length (h : ℕ) : Slot h → ℕ
  | none => depth h
  | some i => i.1.val

@[expose] public def order (h : ℕ) : Slot h → ℕ
  | none => 256
  | some i => i.2.val

@[expose] public def cap (h : ℕ) : Slot h → ℝ
  | none => 3
  | some i => (scale h)^(i.2.val+1)

public lemma shorter (h : ℕ) (i : Slot h) : length h i ≤ depth h := by
  cases i with
  | none => exact le_rfl
  | some i => exact i.1.isLt.le

public lemma cap_pos (h : ℕ) (i : Slot h) : 0 < cap h i := by
  cases i with
  | none => exact (by norm_num : (0:ℝ) < 3)
  | some i => exact pow_pos (scale_pos h) _

@[expose] public def part (c z : ℂ) (h : ℕ) (i : Slot h) :=
  cut c z h (length h i) (order h i) (cap h i)

public theorem covered_tube (u : 0 < h) (s : NoShort c (depth h)) (e : ‖c‖ ≤ 3)
    (l : depth h ≤ n) (z : ℂ) :
    {x | ‖(quad c)^[n] x‖ ≤ 1} ∩ ball z (radius h) ⊆ ⋃ i : Slot h, part c z h i := by
  rintro x ⟨b,d⟩
  have A := confined e l b
  rcases stop u s e x with H|⟨j,_,q,m,k,H,W⟩
  · exact mem_iUnion.mpr ⟨none,d,A,H,all_cost s A le_rfl H,A _ le_rfl⟩
  have v : Clear c x m ((scale h)^128) := fun i y ↦
    (pow_le_pow_of_le_one (scale_pos h).le (scale_le h) q.le).trans (H _ y)
  exact mem_iUnion.mpr ⟨some (⟨m,k⟩,⟨j,q⟩),d,A,v,hit_cost s A k.le H W,W⟩
end Tube

end
end MandelbrotArea.Periods.Backward
