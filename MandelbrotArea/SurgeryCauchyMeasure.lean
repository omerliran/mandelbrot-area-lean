module

public import MandelbrotArea.SurgeryCauchyRoom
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
# Packing a finite collection of disks around an omitted point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

variable {ι : Type*} {I : Finset ι} {X : ι → ℂ} {D : ι → ℝ}

/-- A local area bound after centering at the pole. -/
public lemma squares (a : 0 ≤ R) (p : ∀ i ∈ I, 0 < D i)
    (b : ∀ i ∈ I, D i ≤ dist z (X i)) (h : ∀ i ∈ I, dist z (X i) ≤ R)
    (d : (I : Set ι).PairwiseDisjoint fun i ↦ ball (X i) (D i)) :
    ∑ i ∈ I, (D i)^2 ≤ (2*R)^2 := by
  have K : (⋃ i ∈ I, ball (X i) (D i)) ⊆ ball z (2*R) := by
    intro y e
    obtain ⟨i,j,v⟩ := mem_iUnion₂.mp e
    apply mem_ball.mpr
    linarith only [dist_triangle y (X i) z,dist_comm (X i) z,mem_ball.mp v,h i j,b i j]
  have m := measureReal_mono (μ:=volume) K measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset d (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),Cut.ball_area _ (by positivity)] at m
  apply le_of_mul_le_mul_right _ Real.pi_pos
  rw [Finset.sum_mul]
  apply le_trans (le_of_eq _) m
  exact Finset.sum_congr rfl fun i e ↦ (Cut.ball_area _ (p i e).le).symm
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
