module

public import MandelbrotArea.SurgerySlidingTrialCost
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The infimum over all bounded trial sequences
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
namespace Obstruction.Sliding
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Upper bounds on the uniform normalized error, allowing any finite
bound on the trial sequence. -/
@[expose] public def feasible (c : ℂ) : Set ℝ :=
  {R | ∃ a, Limited a ∧ ∀ n, defect c a n ≤ R * Renorm.weights c n}

@[expose] public def optimalCost (c : ℂ) := sInf (feasible c)

public lemma positive_cost (h : R ∈ feasible c) : 0 ≤ R := by
  obtain ⟨a,_,w⟩ := h
  have y := w 0
  rw [defect,Renorm.weights_zero,mul_one] at y
  exact (norm_nonneg _).trans y

public lemma trivial_cost (c : ℂ) : 1 ∈ feasible c := by
  refine ⟨0,⟨0,le_rfl,by simp⟩,fun n ↦ ?_⟩
  rw [← residual_cost,residualTest,transfer_zero,zero_add,sub_zero]
  exact bound_mean c (fun _ ↦ norm_one.le) n

public lemma optimal_le (h : R ∈ feasible c) : optimalCost c ≤ R :=
  csInf_le ⟨0,fun _ h ↦ positive_cost h⟩ h

public theorem optimal_range (c : ℂ) : optimalCost c ∈ Icc (0:ℝ) 1 :=
  ⟨le_csInf ⟨1,trivial_cost c⟩ (fun _ h ↦ positive_cost h),optimal_le (trivial_cost c)⟩

public theorem arbitrarily_close (h : optimalCost c < R) :
    ∃ a, Limited a ∧ ∀ n, defect c a n ≤ R * Renorm.weights c n := by
  obtain ⟨K,⟨a,b,w⟩,v⟩ := exists_lt_of_csInf_lt (show (feasible c).Nonempty from
    ⟨1,trivial_cost c⟩) h
  exact ⟨a,b,fun n ↦ (w n).trans (mul_le_mul_of_nonneg_right v.le (weights_pos c n).le)⟩
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
