module

public import MandelbrotArea.SurgerySlidingPeak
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
# Exact optimum as the limit of normalized sliding sums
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

/-- The explicit trials attain the infimal cost in the limit. -/
public theorem convergence (s : InfiniteReturns c) :
    Tendsto (peak c) atTop (𝓝 (optimalCost c)) := by
  rw [tendsto_order]
  constructor
  · intro R v
    filter_upwards [eventually_gt_atTop 0] with m g
    exact v.trans_le (optimal_le (peak_feasible s g))
  intro R v
  obtain ⟨B,g,y⟩ := exists_between v
  obtain ⟨a,⟨K,_,b⟩,x⟩ := arbitrarily_close g
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (2*K/(R-B)))] with m k f
  apply (peak_bound s k b x).trans_lt
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by exact_mod_cast k : (0:ℝ) < m),mul_comm (R-B)]
  exact (div_lt_iff₀ (sub_pos.mpr y)).mp f

public theorem vanishing (c : ℂ) : optimalCost c = 0 ↔ Coherent c := by
  constructor
  · intro z ε e
    obtain ⟨a,⟨K,_,b⟩,x⟩ := arbitrarily_close (z.trans_lt e)
    exact ⟨max 1 K,le_max_left _ _,a,fun i ↦ (b i).trans (le_max_right _ _),x⟩
  intro h
  refine le_antisymm (le_of_forall_pos_le_add fun ε g ↦ ?_) (optimal_range c).1
  obtain ⟨R,p,a,b,y⟩ := h ε g
  rw [zero_add]
  exact optimal_le ⟨a,⟨R,zero_le_one.trans p,b⟩,y⟩
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
