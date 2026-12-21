module

public import MandelbrotArea.FaberPole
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Boundary terms in the pairing of two different pole orders
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

public lemma boundary_terms (h : z ∈ sphere (0:ℂ) R) (p : 0 < R) (l : m ≤ d)
    (a : AnalyticAt ℂ v z) :
    z*form (singular d u) (singular m v) z - z*form u v z =
      (z^d*(z*deriv v z)-(m:ℂ)*z^(d-m))/((R:ℂ)^2)^d +
        conj (-(m:ℂ)*z^m*u z/((R:ℂ)^2)^m) + 0 := by
  have y : z ≠ 0 := norm_pos_iff.mp (p.trans_eq (mem_sphere_zero_iff_norm.mp h).symm)
  have c : z^d * (z^m)⁻¹ = z^(d-m) := by
    rw [← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ y),← pow_add,Nat.sub_add_cancel l]
  have q := (boundary_power h p m).2
  rw [form,form,mul_left_comm z (conj _),singular_deriv y a,singular,map_add,
    (boundary_power h p d).1,map_div₀,map_mul,map_mul,map_neg,Complex.conj_natCast,
    map_pow _ ((R:ℂ)^2),map_pow _ (R:ℂ),Complex.conj_ofReal]
  rw [← c,q]
  ring
end
end MandelbrotArea.Faber
