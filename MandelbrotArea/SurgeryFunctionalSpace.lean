module

public import MandelbrotArea.SurgeryFunctionalMeans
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
# Linear space of admissible tests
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
namespace Obstruction
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma cost_add (c : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    costSum c (a+b) n ≤ costSum c a n + costSum c b n := by
  rw [costSum,costSum,costSum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.add_apply,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

public lemma cost_smul (c z : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    costSum c (z • a) n = ‖z‖ * costSum c a n := by
  simp only [costSum,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,norm_mul,mul_assoc]

@[expose] public def space (c : ℂ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | Admissible c a}
  zero_mem' := admissible_of_limited c ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro a b ⟨R,u⟩ ⟨S,v⟩
    refine ⟨R+S,?_⟩
    filter_upwards [u,v] with n h k
    rw [add_mul]
    exact (cost_add c a b n).trans (add_le_add h k)
  smul_mem' := by
    rintro z a ⟨R,u⟩
    refine ⟨‖z‖*R,?_⟩
    filter_upwards [u] with n h
    rw [cost_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg z)
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
