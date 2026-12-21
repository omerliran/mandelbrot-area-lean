module

public import MandelbrotArea.RadialSumPackedSigned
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
# Three quadratic forms for the first two periods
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

@[expose] public def pair (s : ℝ) (a b : ℂ) :=
  a*conj a*entry s 0 0 + a*conj b*entry s 0 1 +
  b*conj a*entry s 1 0 + b*conj b*entry s 1 1

public lemma affine (q : Scale s) (h : AnalyticOnNhd ℂ f (ball 0 1))
    (p : ∀ z ∈ ball (0:ℂ) 1, deriv f z = a+b*z) :
    (potential s f:ℂ) = pair s a b := by
  let A : ℕ → ℂ := fun i ↦ if i = 0 then a else b
  have E : EqOn (density f)
      (fun z ↦ ((‖∑ i ∈ Finset.range 2, A i*z^i‖^2:ℝ):ℂ)) (ball 0 1) := by
    intro z m
    simp [density,p _ m,Finset.sum_range_succ,A]
  rw [← recover q h,eq_on q E,kernel_formula q,kernel,Finset.sum_product]
  simp [pair,Finset.sum_range_succ,A,add_assoc]

public theorem main_value (q : Scale s) :
    (potential s (extended first):ℂ) = pair s (1/2) (-1/2) := by
  apply affine q (Moments.dirichlet first)
  intro z m
  rw [cardioid_in m]
  ring

public theorem second_value (q : Scale s) :
    (potential s (extended Quadratic.disk):ℂ) = pair s (1/4) 0 := by
  apply affine q (Moments.dirichlet Quadratic.disk)
  intro z m
  rw [disk_in m,zero_mul,add_zero]

public theorem second_inherited (q : Scale s) :
    (inherited s (first,halfTurn):ℂ) = pair s (1/4-(s:ℂ)/32) (s/32) := by
  change (potential s (child s halfTurn (extended first)):ℂ) = _
  apply affine q (child_analytic q _ (Moments.dirichlet first))
  intro z l
  have m := maps q halfTurn l
  rw [(child_deriv q _ (Moments.dirichlet first _ m).differentiableAt).deriv,cardioid_in m,
    factorized]
  norm_num [halfTurn,ratio,radius,discount,order_minus]
  ring

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
