module

public import MandelbrotArea.RadialSumInversionHankel
public import MandelbrotArea.RadialSumInversionCircles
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# No nontrivial finite recurrence unless the exceptional area is zero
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



variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}
namespace Moments
variable {l : ℕ} {w₀ : ℝ}
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

public theorem strict (h : Region E) (d : volume E ≠ 0)
    {p : Polynomial ℝ} (t : p ≠ 0) (k : ℕ) :
    0 < transform p (transform p (data E)) k := by
  have r (j : ℕ) : IntegrableOn (shiftWeight (fun _ ↦ 1) j) E := by
    unfold shiftWeight
    simpa only [mul_one] using h.integrable (j+2)
  have u (j) := integrate p _ r j
  have v (l) : IntegrableOn (shiftWeight (fun c ↦ p.eval (weight c)) l) E := by
    simpa only [one_mul] using (u l).1
  have e : (fun j ↦ ∫ c in E, shiftWeight (fun z ↦ p.eval (weight z)) j c) =
      transform p (data E) := by
    funext j
    unfold data
    simpa only [one_mul,shiftWeight,mul_one] using (u j).2
  obtain ⟨a,b⟩ := integrate p _ v k
  rw [e] at b
  rw [← b]
  simp only [← sq] at a ⊢
  exact positive_form h d t (k+2) a

/-- Even a short block of consecutive linear relations with
the same coefficients suffices. -/
public theorem finite_test {p : Polynomial ℝ} (t : p ≠ 0) (k : ℕ) :
    (∀ i ≤ p.natDegree, transform p difference (k+i) = 0) ↔ volume exceptional = 0 := by
  rw [defect_data]
  constructor
  · intro y
    by_contra q
    have v := strict residual q t k
    have u : transform p (transform p (data exceptional)) k = 0 := by
      apply Finset.sum_eq_zero
      intro j m
      rw [y j (Nat.le_of_lt_succ (Finset.mem_range.mp m)),mul_zero]
    exact v.ne' u
  intro u i _
  simp [transform,data,Measure.restrict_eq_zero.mpr u]

public theorem recurrence :
    (∃ p : Polynomial ℝ, p ≠ 0 ∧ ∀ᶠ k in atTop, transform p difference k = 0) ↔
      volume exceptional = 0 := by
  constructor
  · rintro ⟨p,t,z⟩
    obtain ⟨k,m⟩ := eventually_atTop.1 z
    exact (finite_test t k).mp (fun i _ ↦ m _ (Nat.le_add_right k i))
  intro u
  exact ⟨1,one_ne_zero,Eventually.of_forall fun k ↦
    (finite_test one_ne_zero k).mpr u 0 (Nat.zero_le _)⟩
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
