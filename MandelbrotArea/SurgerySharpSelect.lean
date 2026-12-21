module

public import MandelbrotArea.SurgerySharpBudget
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
# A regular disjoint family realizes every strict lower bound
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
open Obstruction.Sliding
namespace Sharp
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public theorem select_grid (s : InfiniteReturns c) (d : δ < optimalCost c) (h : 0 ≤ M) :
    ∀ᶠ m : ℕ in atTop, ∃ᶠ n in atTop, ∃ j < m,
      δ * Renorm.weights c n < ∑ l ∈ grid m n j, gain c M l := by
  obtain ⟨R,y,v⟩ := exists_between d
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (2*M/(R-δ)))] with m g k
  apply (Obstruction.Sliding.recurrent s v g).mono
  intro n b
  have p := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sub_pos.mpr y)).mp k) (weights_pos c n)
  have u : (∑ _j ∈ Finset.range m, δ * Renorm.weights c n) <
      ∑ j ∈ Finset.range m, ∑ l ∈ grid m n j, gain c M l := by
    apply lt_of_lt_of_le _ (budget c h g n)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    linarith only [p,b]
  obtain ⟨j,w,z⟩ := Finset.exists_lt_of_sum_lt u
  exact ⟨j,Finset.mem_range.mp w,z⟩

public theorem grids (s : InfiniteReturns c) (d : δ < optimalCost c)
    (h : 0 ≤ M) (k : ℕ) :
    ∃ m > k, ∃ n > k, ∃ j < m,
      δ * Renorm.weights c n < ∑ l ∈ grid m n j, gain c M l := by
  obtain ⟨m,g,v⟩ := ((eventually_gt_atTop k).and (select_grid s d h)).exists
  obtain ⟨n,u,b⟩ := (v.and_eventually (eventually_gt_atTop k)).exists
  exact ⟨m,g,n,b,u⟩
end Sharp
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
