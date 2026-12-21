module

public import MandelbrotArea.SurgeryYoungTail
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
# A uniform bound at every controlled tail start
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

public lemma Tube.error (T : Tube c n R L ρ) (s : InfiniteReturns c)
    (d : dist a c ≤ L) (u : R*‖dyn c n‖ ≤ ‖critical n c‖) :
    ‖critical n a-Shadow.line c a n‖ ≤ ‖critical n c‖/8 := by
  have g := T.pos
  have x := mul_le_mul T.thin u (show 0 ≤ R*‖dyn c n‖ by positivity)
    (by norm_num)
  linarith only [T.track s d le_rfl,x]

public lemma Tube.final_bound (T : Tube c n R L ρ) (s : InfiniteReturns c)
    (d : dist a c ≤ L) (u : R*‖dyn c n‖ ≤ ‖critical n c‖)
    (h : L*‖deriv (critical n) c‖ ≤ 4*‖critical n c‖) :
    ‖critical n a‖ ≤ 6*‖critical n c‖ := by
  have l := T.error s d u
  have m := norm_add_le (critical n c) ((a-c)*deriv (critical n) c)
  rw [norm_mul,← dist_eq_norm] at m
  linarith only [l,norm_sub_norm_le (critical n a) (Shadow.line c a n),
    show ‖Shadow.line c a n‖ ≤ _ from m,h,
    mul_le_mul_of_nonneg_right d (norm_nonneg (deriv (critical n) c)),norm_nonneg (critical n c)]

public lemma Tube.capped (T : Tube c n R L ρ) (s : InfiniteReturns c)
    (d : dist a c ≤ L) (u : R*‖dyn c n‖ ≤ ‖critical n c‖)
    (h : L*‖deriv (critical n) c‖ ≤ 4*‖critical n c‖)
    (v : i ≤ n) (e : ‖dyn c (n+1)‖ ≤ B*‖dyn c i‖) :
    ‖tail (n+1) i a‖ ≤ 12*B/ρ := by
  have y := T.final_bound s d u h
  have g := T.thickness
  have x := mul_le_mul y (T.slope s d v) (by positivity) (by positivity)
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at e
  rw [successor a v,norm_mul,norm_mul,Complex.norm_two,le_div_iff₀ g]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s.nonzero i))
  linarith only [x,e]
end Young

end
end MandelbrotArea.Periods.Surgery
