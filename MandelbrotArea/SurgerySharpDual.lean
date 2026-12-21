module

public import MandelbrotArea.SurgerySharpNormalize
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
# The primal infimum equals the largest admissible dual constant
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

open Obstruction

public theorem attaining (s : InfiniteReturns c) (d : 0 < optimalCost c) :
    ∃ (N : ℕ → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (L : Dual),
      Tight c N S ∧ Realizes c N S L ∧ Invariant c (optimalCost c) L := by
  obtain ⟨N,S,h⟩ := exists_tight s d
  obtain ⟨L,u⟩ := linear_limit (half_pos d) h.base
  exact ⟨N,S,L,h,u,optimal_law s d h u⟩

public theorem maximal {L : Dual} (h : Invariant c δ L) (d : 0 < δ) : δ ≤ optimalCost c := by
  refine le_csInf (show (feasible c).Nonempty from ⟨1,trivial_cost _⟩) ?_
  rintro R ⟨a,b,y⟩
  exact obstruction d h b (positive_cost (c:=c) ⟨a,b,y⟩) (Eventually.of_forall y)

public theorem sharp_joint (s : InfiniteReturns c) (u : Computes c a z) (p : 0 ≤ R)
    (h : ∀ᶠ n in atTop, costSum c a n ≤ R * Renorm.weights c n) :
    optimalCost c * ‖z‖ ≤ R := by
  rcases (optimal_range c).1.eq_or_lt with d|d
  · rw [← d,zero_mul]; exact p
  obtain ⟨N,S,L,v,w,g⟩ := attaining s d
  have f := g.dominated p h
  rwa [(compute s (half_pos d) v.base w u).2,le_div_iff₀ d,mul_comm] at f
end Sharp
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
