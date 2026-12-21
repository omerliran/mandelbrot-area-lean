module

public import MandelbrotArea.TraceTubeVacant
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

/-!
# A finite stopping rule at dyadic scales
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

@[expose] public def scale (h : ℕ) : ℝ := ((2:ℝ)^h)⁻¹
@[expose] public def depth (h : ℕ) : ℕ := 1024*h

public lemma scale_pos (h : ℕ) : 0 < scale h := by unfold scale; positivity

public lemma scale_le (h : ℕ) : scale h ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

public lemma times (u : 0 < h) (s : NoShort c (depth h)) (e : ‖c‖ ≤ 3) :
    Quiet c (depth h) (20*h) ((scale h)^64) := by
  apply Backward.quiet s (by norm_num : (4:ℝ) ≤ 6) (by linarith only [e])
    (pow_pos (scale_pos h) _)
  rw [scale,inv_pow,← pow_mul,← div_eq_mul_inv,div_le_one (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 6) (show (6:ℝ) ≤ 2^3 by norm_num) (20*h)) (by norm_num)) ?_
  rw [← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- End the segment at full depth or at a first entrance across a
factor 2^h. The initial point can already be inside the small disk. -/
public theorem stop (u : 0 < h) (s : NoShort c (depth h)) (e : ‖c‖ ≤ 3) (z : ℂ) :
    Clear c z (depth h) ((scale h)^128) ∨
    ∃ j : ℕ, 64 ≤ j ∧ j < 128 ∧ ∃ m < depth h,
      Clear c z m ((scale h)^j) ∧ ‖(quad c)^[m] z‖ ≤ (scale h)^(j+1) := by
  classical
  obtain ⟨j,a,b,E⟩ := empty_band (scale_pos h) (scale_le h) (times u s e)
    (by omega) (by unfold depth;omega) z
  by_cases y : ∃ i, i < depth h ∧ ‖(quad c)^[i] z‖ < (scale h)^j
  · obtain ⟨l,v⟩ := Nat.find_spec y
    refine Or.inr ⟨j,a,b,Nat.find y,l,?_,E _ l.le v⟩
    intro i w
    exact le_of_not_gt fun g ↦ Nat.find_min y w ⟨w.trans l,g⟩
  left
  intro i l
  exact (pow_le_pow_of_le_one (scale_pos h).le (scale_le h) b.le).trans
    (le_of_not_gt fun g ↦ y ⟨i,l,g⟩)
end Tube

end
end MandelbrotArea.Periods.Backward
