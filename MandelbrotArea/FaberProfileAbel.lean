module

public import MandelbrotArea.FaberProfileFourier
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

public import Ray.Multibrot.Tail
/-!
# Recovering a signed sum with only finitely many negative terms
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

public lemma abel_nonneg {F : ℕ → ℕ → ℝ} {X Z : ℕ → ℝ}
    (p : ∀ i, 0 ≤ X i) (u : ∀ i, Tendsto (fun n ↦ F n i) atTop (𝓝 (X i)))
    (e : ∀ n i, 0 ≤ F n i ∧ F n i ≤ X i) (h : ∀ n, HasSum (F n) (Z n))
    (t : Tendsto Z atTop (𝓝 s)) : HasSum X s := by
  have b (S : Finset ℕ) : ∑ i ∈ S, X i ≤ s := by
    apply le_of_tendsto_of_tendsto' (tendsto_finsetSum S fun i _ ↦ u i) t
    intro n
    rw [← (h n).tsum_eq]
    exact (h n).summable.sum_le_tsum _ (fun i _ ↦ (e n i).1)
  have g := summable_of_sum_le p b
  have l : s ≤ ∑' i, X i := le_of_tendsto' t fun n ↦ by
    rw [← (h n).tsum_eq]
    exact (h n).summable.tsum_le_tsum (fun i ↦ (e n i).2) g
  rw [← le_antisymm (g.tsum_le_of_sum_le b) l]
  exact g.hasSum

public lemma abel {X : ℕ → ℝ} (p : ∀ i ≥ d, 0 ≤ X i)
    (q : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ 1) (u : Tendsto ρ atTop (𝓝 1))
    (h : ∀ n, HasSum (fun i ↦ X i*(ρ n)^i) (Y n)) (v : Tendsto Y atTop (𝓝 s)) :
    HasSum X s := by
  have e (i : ℕ) : Tendsto (fun n ↦ X i*(ρ n)^i) atTop (𝓝 (X i)) := by
    simpa only [one_pow,mul_one] using (u.pow i).const_mul (X i)
  have b := v.sub (tendsto_finsetSum (range d) fun i _ ↦ e i)
  apply (hasSum_nat_add_iff' d).mp
  refine abel_nonneg (F:=fun n i ↦ X (i+d)*(ρ n)^(i+d))
    (fun i ↦ p _ (Nat.le_add_left ..)) (fun i ↦ e _) ?_
    (fun n ↦ (hasSum_nat_add_iff' d).mpr (h n)) b
  intro n i
  have l := p (i+d) (Nat.le_add_left ..)
  exact ⟨mul_nonneg l (pow_nonneg (q n).1 _),
    mul_le_of_le_one_right l (pow_le_one₀ (q n).1 (q n).2)⟩
end Profile
end
end MandelbrotArea.Faber
