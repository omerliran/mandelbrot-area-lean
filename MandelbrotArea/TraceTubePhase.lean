module

public import MandelbrotArea.TraceTubeSlices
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
# A uniform vertical mass estimate independent of the tube center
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

public theorem small_valence (u : 0 < h) (s : NoShort c (depth h)) (e : ‖c‖ ≤ 3)
    (l : depth h ≤ n) :
    Valence ((quad c)^[n])
      ({x | ‖(quad c)^[n] x‖ ≤ 1} ∩ ball z (radius h)) (2*2^(n-depth h)) := by
  have Q : Valence ((quad c)^[depth h])
      ({x | ‖(quad c)^[n] x‖ ≤ 1} ∩ ball z (radius h)) 2 := by
    intro w I U
    apply two u s e I (z:=z) (w:=w)
    intro x m
    obtain ⟨⟨a,b⟩,k⟩ := U x m
    exact ⟨confined e l a,mem_ball.mp b,k⟩
  have t := serial Q (in_phase c (n-depth h))
  rwa [← iterate_add,Nat.sub_add_cancel l] at t

public theorem phase_bound (u : 0 < h) (s : NoShort c (depth h)) (e : ‖c‖ ≤ 3)
    (l : depth h ≤ n) (z : ℂ) :
    (∫⁻ x in ball z (radius h), phase n c x) ≤ 2*(2:ℝ≥0∞)^(n-depth h)*NNReal.pi := by
  have b : MeasurableSet {x | ‖(quad c)^[n] x‖ ≤ 1} :=
    measurableSet_le ((joint n).comp (continuous_const.prodMk continuous_id)).norm.measurable
      measurable_const
  rw [phase_set]
  have A := area (fun x ↦ iterate_entire c n x (mem_univ _))
    (small_valence (z:=z) u s e l) (b.inter measurableSet_ball)
    (measurableSet_closedBall (x:=(0:ℂ)) (ε:=1))
    (fun x m ↦ mem_closedBall_zero_iff.mpr m.1)
  simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Complex.volume_closedBall,
    ENNReal.ofReal_one,one_pow,one_mul] using A
end Tube

end
end MandelbrotArea.Periods.Backward
