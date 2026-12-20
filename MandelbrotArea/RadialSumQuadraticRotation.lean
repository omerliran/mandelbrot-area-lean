module

public import MandelbrotArea.RadialSumQuadraticRegion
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

import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Separation from every logarithm of another rational angle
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

variable {v : Turn}

/-- A lower bound independent of the choice of logarithm or of primitive
representatives of the second rational angle. -/
public lemma rotation_distance (p : 0 < d) (e : w^d = 1) (b : w ≠ v.val)
    (j : w*Complex.exp a = v.val*Complex.exp z) :
    2*π ≤ (orderOf v.val:ℝ)*(d:ℝ)*‖a-z‖ := by
  let m := orderOf v.val*d
  have t : w ≠ 0 := fun r ↦ by simp [r,zero_pow p.ne'] at e
  have y : Complex.exp (a-z) = v.val/w := by
    rw [Complex.exp_sub,div_eq_div_iff (Complex.exp_ne_zero _) t,mul_comm]
    exact j
  have u : Complex.exp ((m:ℂ)*(a-z)) = 1 := by
    rw [Complex.exp_nat_mul,y,div_pow,
      show v.val^m = 1 by rw [show m = orderOf v.val*d from rfl,pow_mul,pow_orderOf_eq_one,one_pow],
      show w^m = 1 by rw [show m = d*orderOf v.val from Nat.mul_comm _ _,pow_mul,e,one_pow],
      div_one]
  obtain ⟨k,l⟩ := Complex.exp_eq_one_iff.mp u
  have ne : k ≠ 0 := by
    intro h
    have mp : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.mul_pos (zero_lt_one.trans v.property) p).ne'
    rw [h,Int.cast_zero,zero_mul] at l
    rw [(mul_eq_zero.mp l).resolve_left mp,Complex.exp_zero] at y
    exact b ((div_eq_one_iff_eq t).mp y.symm).symm
  have z₀ : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs ne
  have l₀ := congrArg (fun a : ℂ ↦ ‖a‖) l
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_intCast,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_I,mul_one,
    m,Nat.cast_mul] at l₀
  rw [l₀]
  exact le_mul_of_one_le_left (by positivity) z₀

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
