module

public import MandelbrotArea.RadialSumPackedSolution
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
# Closed evaluation for polynomial derivatives of any degree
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

public lemma eq_on (a : Scale s) (h : EqOn f g (ball 0 1)) :
    evaluate s f = evaluate s g :=
  tsum_congr (layer_congr a h)

@[expose] public def kernel (s : ℝ) (I : Finset ℕ) (A : ℕ → ℂ) :=
  ∑ x ∈ I ×ˢ I, (A x.1*conj (A x.2))*entry s x.1 x.2

public lemma kernel_formula (a : Scale s) (I : Finset ℕ) (A : ℕ → ℂ) :
    evaluate s (fun z ↦ ((‖∑ i ∈ I, A i*z^i‖^2:ℝ):ℂ)) = kernel s I A := by
  let F (x : ℕ × ℕ) (z : ℂ) := (A x.1*conj (A x.2))*basis x.1 x.2 z
  have E : (fun z ↦ ((‖∑ i ∈ I, A i*z^i‖^2:ℝ):ℂ)) =
      fun z ↦ ∑ x ∈ I ×ˢ I, F x z := by
    funext z
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,Finset.sum_mul_sum,
      Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [F,basis,map_mul,map_pow]
    ring
  rw [E,sum a _ F (fun x _ ↦ (continuous_const.mul (continuous_basis _ _)).continuousOn)]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul _ _ _)

public lemma named_conjugate (h : IsAlgebraic ℚ z) : Named (conj z) :=
  named_algebraic (IsAlgebraic.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ) h)

public lemma kernel_named (a : Scale s) (b : Named (s:ℂ)) (I : Finset ℕ) {A : ℕ → ℂ}
    (h : ∀ i ∈ I, IsAlgebraic ℚ (A i)) : Named (kernel s I A) := by
  apply named_sum
  intro x m
  obtain ⟨l,r⟩ := Finset.mem_product.mp m
  exact named_mul (named_mul (named_algebraic (h _ l)) (named_conjugate (h _ r)))
    (finite_moment a b _ _)

/-- All generations have a finite evaluation for every chart
whose derivative on the disk is an algebraic polynomial. -/
public theorem polynomial (a : Scale s) (b : Named (s:ℂ)) (h : AnalyticOnNhd ℂ f (ball 0 1))
    (I : Finset ℕ) {A : ℕ → ℂ} (u : ∀ i ∈ I, IsAlgebraic ℚ (A i))
    (p : ∀ z ∈ ball (0:ℂ) 1, deriv f z = ∑ i ∈ I, A i*z^i) :
    Named (potential s f:ℂ) := by
  have E : EqOn (density f) (fun z ↦ ((‖∑ i ∈ I, A i*z^i‖^2:ℝ):ℂ)) (ball 0 1) := by
    intro z m
    rw [density,p z m]
  rw [← recover a h,eq_on a E,kernel_formula a]
  exact kernel_named a b _ u

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
