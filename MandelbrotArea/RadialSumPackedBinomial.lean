module

public import MandelbrotArea.RadialSumPackedRadial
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
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
/-!
# Exact expansion of a shifted mixed monomial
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

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

@[expose] public def box (i j : ℕ) := Finset.range (i+1) ×ˢ Finset.range (j+1)
@[expose] public def binomial (i j : ℕ) (x : ℕ × ℕ) :=
  (i.choose x.1:ℂ)*(j.choose x.2:ℂ)

@[expose] public def block (s : ℝ) (i j : ℕ) (x : ℕ × ℕ) (v : Turn) :=
  basis i j v.val * (radius s v:ℂ)^(x.1+x.2) *
    ((1-radius s v:ℝ):ℂ)^(i-x.1+(j-x.2)) * binomial i j x

public lemma factorized (s : ℝ) (v : Turn) (z : ℂ) :
    insert s v z = v.val * ((radius s v:ℂ)*z + ((1-radius s v:ℝ):ℂ)) := by
  rw [insert,center]
  ring

public lemma expand_basis (s : ℝ) (i j : ℕ) (v : Turn) (z : ℂ) :
    basis i j (insert s v z) = ∑ x ∈ box i j, block s i j x v * basis x.1 x.2 z := by
  rw [basis,factorized,map_mul,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    mul_pow,mul_pow (conj v.val),add_pow,add_pow,box,Finset.sum_product]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [block,basis,binomial,pow_add,mul_pow]
  ring

public lemma expand_average (a : Scale s) (i j : ℕ) (v : Turn) :
    evaluate s (basis i j ∘ insert s v) =
      ∑ x ∈ box i j, block s i j x v * entry s x.1 x.2 := by
  let F := fun (x : ℕ × ℕ) (z : ℂ) ↦ block s i j x v * basis x.1 x.2 z
  have D : basis i j ∘ insert s v = fun z ↦ ∑ x ∈ box i j, F x z :=
    funext (expand_basis s i j v)
  rw [D,sum a _ F (fun x _ ↦ (continuous_const.mul (continuous_basis _ _)).continuousOn)]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul _ _ _)

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
