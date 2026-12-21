module

public import MandelbrotArea.TraceLooseEnding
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A uniform quadratic clearance loss for any segment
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
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {T : ℕ}

/-- The last visit, if any, contributes an initial factor which
pays for the terminal radius of the prefix. -/
public lemma finish {C : ℝ} (H : Wait L δ T) (d : δ ≤ 1) (K : 1 ≤ C)
    (M : ∀ {c z : ℂ} {n : ℕ}, Free c z → Clear c z n δ → Confined c z n →
      1 ≤ C * (L^n * ‖mulAt c z n‖))
    (s : Free c z) (e : ‖c‖ ≤ 3) (g : Confined c z n)
    (a : 0 < b) (v : b ≤ δ) (u : Clear c z n b) :
    b^2 ≤ 12*C * (L^n * ‖mulAt c z n‖) := by
  have R := H.base
  have P := zero_lt_one.trans R
  have Q := zero_lt_one.trans_le K
  by_cases y : Clear c z n δ
  · have p := pow_le_one₀ (n:=2) a.le (v.trans d)
    linarith only [p,M s y g]
  obtain ⟨i,f,B,U⟩ := prior y
  let m := n-(i+1)
  have J : i+1+m = n := Nat.add_sub_of_le f
  let x := (quad c)^[i+1] z
  have A : Clear c x m δ := by
    intro j l
    unfold x
    rw [← iterate_add_apply]
    exact U _ (by omega) (by omega)
  have Y : Confined c x m := by
    intro j l
    unfold x
    rw [← iterate_add_apply]
    exact g _ (by omega)
  have Z := M (s.shift (i+1)) A Y
  have D := ending H d s e (start g) a v
    (show Clear c z i b from fun j l ↦ u j (l.trans f)) B.le
  rw [max_eq_right (u i f)] at D
  have T₀ : 1 ≤ L * (C * (L^m * ‖mulAt c x m‖)) :=
    one_le_mul_of_one_le_of_one_le R.le Z
  refine (D.trans (le_mul_of_one_le_left (by positivity) T₀)).trans ?_
  rw [← J,chain,step,pow_add,pow_succ]
  change _ ≤ 12*C * (L^i*L*L^m * (‖mulAt c x m‖ * _))
  linarith only [show 0 ≤ C*L^i*L*L^m*‖mulAt c x m‖*‖(quad c)^[i] z‖*‖mulAt c z i‖ by positivity]

/-- The constant is independent of the clearance b, the depth,
the orbit and the parameter. No exclusion on cycles is needed. -/
public theorem derivative (p : 1 < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c z : ℂ} {n : ℕ} {b : ℝ},
      Free c z → ‖c‖ ≤ 3 → Confined c z n → 0 < b → b ≤ 1 → Clear c z n b →
      b^2 ≤ C * (L^n * ‖mulAt c z n‖) := by
  obtain ⟨δ,T,H,d⟩ := choose p
  obtain ⟨C,k,M⟩ := away p H.pos
  have y := H.pos
  refine ⟨12*C/δ^2,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ y.le d).trans (by linarith)
  intro c z n b s e g a v u
  have D := finish H d k M s e g (mul_pos y a) (mul_le_of_le_one_right y.le v)
    (fun i l ↦ (mul_le_of_le_one_left a.le d).trans (u i l))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [mul_pow,mul_comm (δ^2)] at D
  exact D
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
