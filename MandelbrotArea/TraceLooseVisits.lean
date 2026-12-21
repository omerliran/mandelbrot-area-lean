module

public import MandelbrotArea.TraceLooseTrace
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
# First entries without an exclusion on the parameter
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

public lemma Free.untrapped (s : Free c z) (p : 0 < r)
    (l : ‖(quad c)^[j] z‖ ≤ 2*r) (i : ℕ) : Untrapped c r i :=
  s j _ (Nat.succ_pos i) 0 _ _ (by linarith)
    (mem_ball_zero_iff.mpr (by linarith))

/-- A visit of this orbit is enough to rule out a short return
of any other orbit at the same parameter and scale. -/
public theorem quiet (s : Free c z) (p : 0 < r)
    (l : ‖(quad c)^[j] z‖ ≤ 2*r) (e : ‖c‖ ≤ 3)
    (v : 2*(6:ℝ)^T*r ≤ 1) (m : ℕ) : Quiet c m T r := by
  intro x b i a _ d
  by_contra! q
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have u : r ≤ 1/2 := by
    linarith only [v,mul_le_mul_of_nonneg_right
      (one_le_pow₀ (n:=T) (by norm_num : (1:ℝ) ≤ 6)) p.le]
  exact s j (n+1) a 0 (4*r) (3*r) (by linarith)
    (mem_ball_zero_iff.mpr (by linarith))
    (return_map (by norm_num : (4:ℝ) ≤ 6) (by linarith) p u
      (gap_size (by norm_num) p v q) b d)

public lemma inverse (s : Free c z) (a : 0 < r) (h : Clear c z n r)
    (t : ‖(quad c)^[n] z‖ ≤ r) :
    Inverse c ((quad c)^[n] z) z n (r/32^(posts c r n).card) :=
  post_inverse_of_untrapped h a t
    (fun i _ ↦ s.untrapped a (t.trans (by linarith : r ≤ 2*r)) i)

public theorem entry (s : Free c z) (a : 0 < r) (h : Clear c z n r)
    (t : ‖(quad c)^[n] z‖ ≤ r) (b : ‖z‖ ≤ 3) (l : 0 < n) :
    r ≤ 12*32^(posts c r n).card * ‖mulAt c z n‖ := by
  have y := (inverse s a h t).slope l
  rw [div_le_iff₀ (by positivity)] at y
  linarith only [y,mul_le_mul_of_nonneg_right b
    (show 0 ≤ (32:ℝ)^(posts c r n).card * ‖mulAt c z n‖ by positivity)]
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
