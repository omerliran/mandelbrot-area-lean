module

public import MandelbrotArea.SurgeryFourierClearance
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
# Weighted means of test sequences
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

/-- Test sequences with uniformly bounded weighted means. -/
@[expose] public def costSum (c : ℂ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), ‖f i‖ * ‖dyn c i‖⁻¹

@[expose] public def Admissible (c : ℂ) (f : ℕ → ℂ) : Prop :=
  ∃ R : ℝ, ∀ᶠ n in atTop, costSum c f n ≤ R * Renorm.weights c n

@[expose] public def Limited (f : ℕ → ℂ) := ∃ R : ℝ, 0 ≤ R ∧ ∀ i, ‖f i‖ ≤ R

public lemma bound_mean (c : ℂ) (u : ∀ i, ‖a i‖ ≤ R) (n : ℕ) :
    costSum c a n ≤ R * Renorm.weights c n := by
  rw [costSum,Renorm.weights,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (u i) (by positivity)

public lemma admissible_of_limited (c : ℂ) (h : Limited a) : Admissible c a := by
  obtain ⟨R,_,u⟩ := h
  exact ⟨R,Eventually.of_forall (bound_mean c u)⟩

public lemma limited_one : Limited (fun _ ↦ 1) :=
  ⟨1,zero_le_one,fun _ ↦ norm_one.le⟩

public lemma limited_add (h : Limited a) (g : Limited b) : Limited (fun i ↦ a i+b i) := by
  obtain ⟨R,v,u⟩ := h
  obtain ⟨r,w,e⟩ := g
  exact ⟨R+r,add_nonneg v w,fun i ↦ (norm_add_le _ _).trans (add_le_add (u i) (e i))⟩

public lemma limited_mul (z : ℂ) (h : Limited a) : Limited (fun i ↦ z * a i) := by
  obtain ⟨R,v,u⟩ := h
  refine ⟨‖z‖*R,by positivity,fun i ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (u i) (norm_nonneg _)
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
