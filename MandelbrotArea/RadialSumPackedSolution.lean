module

public import MandelbrotArea.RadialSumPackedMatrix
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
# Finite solution of every mixed moment in the closed-form grammar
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

public lemma nonsingular (a : Scale s) (i j : ℕ) :
    1 - matrix s i j (i,j) ≠ 0 := by
  intro h
  have D := (diagonal_bound a i j).trans_lt (mass_lt (by decide))
  rw [← sub_eq_zero.mp h,norm_one] at D
  exact D.false

public theorem solve (a : Scale s) (i j : ℕ) :
    entry s i j =
      ((origin i j:ℂ) + ∑ x ∈ (box i j).erase (i,j), matrix s i j x * entry s x.1 x.2) /
      (1 - matrix s i j (i,j)) := by
  have p : (i,j) ∈ box i j := by simp [box]
  have H := triangular a i j
  rw [← Finset.sum_erase_add _ _ p] at H
  apply (eq_div_iff (nonsingular a i j)).mpr
  linear_combination H

public lemma drop {x : ℕ × ℕ} (h : x ∈ (box i j).erase (i,j)) :
    x.1+x.2 < i+j := by
  simp only [box,Finset.mem_erase,Finset.mem_product,Finset.mem_range,Ne,
    Prod.ext_iff,not_and] at h
  omega

/-- Every mixed moment, including all generations, has a finite
value in the allowed grammar. No convergence rate is needed in
the construction of the expression. -/
public theorem finite_moment (a : Scale s) (b : Named (s:ℂ)) (i j : ℕ) :
    Named (entry s i j) := by
  suffices H : ∀ n i j, i+j = n → Named (entry s i j) from H _ _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j E
    rw [solve a i j]
    refine named_div (named_add (named_origin i j) (named_sum _ ?_))
      (named_sub named_one (matrix_named b _ _ _)) (nonsingular a _ _)
    intro x m
    exact named_mul (matrix_named b _ _ _) (ih _ ((drop m).trans_eq E) _ _ rfl)

public theorem scale_four_thirds : Scale (4/3) :=
  ⟨by norm_num,le_rfl⟩

public lemma four_thirds_named : Named ((4/3:ℝ):ℂ) := by
  have a : Expressible 4 := by simpa using Expressible.nat 4
  have b : Expressible 3 := by simpa using Expressible.nat 3
  exact named_real _ (a.div b (by norm_num))

public theorem solved (i j : ℕ) :
    ∃ e : Candidate.Swarm.ClosedForm, e.valid ∧ e.value = entry (4/3) i j :=
  finite_moment scale_four_thirds four_thirds_named i j

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
