module

public import MandelbrotArea.FaberMix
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
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Complex polarization of the coefficients and integrals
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

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
@[expose] public def polarize (A B C D : ℂ) := ((C-A-B) - I*(D-A-B))/2

public lemma recover (t x y : ℂ) :
    polarize (t*(conj x*x)) (t*(conj y*y))
      (t*(conj (x+1*y)*(x+1*y))) (t*(conj (x+I*y)*(x+I*y))) = t*(conj x*y) := by
  simp only [polarize,one_mul,map_add,map_mul,Complex.conj_I]
  linear_combination (t*(conj y*x-conj x*y + I*(conj y*y))/2) * Complex.I_sq

public lemma Dirichlet.polarize_coeff (h : Dirichlet u) (k : Dirichlet v) (j : ℕ) :
    polarize (entry u u j) (entry v v j)
      (entry (Faber.mix u v 1) (Faber.mix u v 1) j) (entry (Faber.mix u v I) (Faber.mix u v I) j) =
        entry u v j := by
  simp only [entry,mix_coeff (h.analytic _ (mem_ball_self one_pos))
    (k.analytic _ (mem_ball_self one_pos))]
  exact recover _ _ _

public lemma integrate_polarize (a : IntegrableOn f S) (b : IntegrableOn g S)
    (p : IntegrableOn u S) (q : IntegrableOn v S) :
    polarize (∫ z in S, f z) (∫ z in S, g z) (∫ z in S, u z) (∫ z in S, v z) =
    ∫ z in S, polarize (f z) (g z) (u z) (v z) := by
  unfold polarize
  have P : IntegrableOn (fun z ↦ u z - f z) S := p.sub a
  have Q : IntegrableOn (fun z ↦ v z - f z) S := q.sub a
  have U : IntegrableOn (fun z ↦ u z - f z - g z) S := P.sub b
  have V : IntegrableOn (fun z ↦ v z - f z - g z) S := Q.sub b
  rw [integral_div,integral_sub U (V.const_mul I),integral_const_mul,
    integral_sub P b,integral_sub Q b,integral_sub p a,integral_sub q a]
end
end MandelbrotArea.Faber
