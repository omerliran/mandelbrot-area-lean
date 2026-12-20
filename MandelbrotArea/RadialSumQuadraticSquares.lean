module

public import MandelbrotArea.RadialSumQuadraticShift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The three entries of the quadratic energy matrix at one attachment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

public lemma shifted_first (w : Turn) (u : Pair) :
    ‖(shift w u).1‖^2 =
      discount 4 w*‖u.1‖^2 +
      2*(discount 4 w+discount 6 w)*(w.val*(u.2*conj u.1)).re +
      (discount 4 w+2*discount 6 w+discount 8 w)*‖u.2‖^2 := by
  simp only [shift,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (ratio_positive w).le,
    unit_norm,mul_one,mul_pow,relative]
  rw [← show ratio w ^ 2 = discount 4 w from ratio_power w 2,
    ← show ratio w ^ 3 = discount 6 w from ratio_power w 3,
    ← show ratio w ^ 4 = discount 8 w from ratio_power w 4]
  ring

public lemma shifted_last (w : Turn) (u : Pair) :
    ‖(shift w u).2‖^2 = discount 8 w*‖u.2‖^2 := by
  simp only [shift,norm_mul,Complex.norm_real,Real.norm_of_nonneg (ratio_positive w).le,
    unit_norm,mul_one,one_mul,mul_pow]
  rw [← show ratio w ^ 4 = discount 8 w from ratio_power w 4]
  ring

private lemma cross_mul (w : Turn) (u : Pair) (t : ℝ) :
    (t:ℂ)*w.val*((t:ℂ)*(w.val*u.2)) *
      conj (-(t:ℂ)*w.val*(u.1+↑(1+t)*(w.val*u.2))) =
    -(t:ℂ)^3*(w.val*(u.2*conj u.1)+↑(1+t)*u.2*conj u.2) := by
  have a : w.val*conj w.val = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_norm,one_pow,Complex.ofReal_one]
  simp only [map_mul,map_neg,map_add,Complex.conj_ofReal]
  calc
    _ = -(t:ℂ)^3*(w.val*conj w.val) *
         (w.val*(u.2*conj u.1)+↑(1+t)*u.2*conj u.2*(w.val*conj w.val)) := by ring
    _ = _ := by rw [a,mul_one,mul_one]

public lemma shifted_mixed (w : Turn) (u : Pair) :
    mixed (shift w u) =
      -(discount 6 w*(w.val*(u.2*conj u.1)).re) -
      (discount 6 w+discount 8 w)*‖u.2‖^2 := by
  simp only [mixed,shift]
  rw [cross_mul,mul_assoc (↑(1+ratio w):ℂ),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,← Complex.ofReal_neg,
    Complex.re_ofReal_mul,Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re,
    ← show ratio w ^ 3 = discount 6 w from ratio_power w 3,
    ← show ratio w ^ 4 = discount 8 w from ratio_power w 4]
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
