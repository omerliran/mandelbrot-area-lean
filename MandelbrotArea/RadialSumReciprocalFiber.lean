module

public import MandelbrotArea.RadialSumQuadraticEarlyTotal
public import MandelbrotArea.RadialSumQuadraticMomentSum
public import MandelbrotArea.RadialSumMovingProject
public import MandelbrotArea.ComponentMass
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

/-!
# The parent polynomial outside the unit disk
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

/-- The parent polynomial has fixed degree for every multiplier,
including those outside the closed disk. -/
@[expose] public def fiber (p : ℕ) (w : ℂ) : Polynomial ℂ :=
  Moving.recover (fun j ↦ Moving.power p j w) (Arithmetic.count p)

public lemma leading (Q : ℕ → ℂ) (d : ℕ) :
    (Moving.recover Q d).coeff d = 1 := by
  rw [Moving.recover,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem d
    (Finset.mem_range.mpr (Nat.lt_succ_self d))]
  · simp [Moving.table]
  intro i _ h
  rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (Ne.symm h)]

public lemma fiber_ne (p : ℕ) (w : ℂ) : fiber p w ≠ 0 := by
  intro e
  have h : (fiber p w).coeff (Arithmetic.count p) = 1 := leading _ _
  rw [e,Polynomial.coeff_zero] at h
  exact zero_ne_one h

public lemma fiber_degree (p : ℕ) (w : ℂ) :
    (fiber p w).natDegree ≤ Arithmetic.count p := by
  unfold fiber Moving.recover
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i h
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp h))

public lemma fiber_card (p : ℕ) (w : ℂ) :
    (fiber p w).roots.toFinset.card ≤ Arithmetic.count p :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (fiber_degree p w))

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
