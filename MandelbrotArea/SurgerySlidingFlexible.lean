module

public import MandelbrotArea.SurgerySlidingSimultaneous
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
# Recovering bounded responses from trials of bounded weighted mean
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

/-- Both the response and its pointwise size may depend on the final horizon.
Only a common bound on its weighted mean is used. -/
@[expose] public def Flexible (c : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ᶠ n in atTop, ∃ a : ℕ → ℂ,
    costSum c a n ≤ B * Renorm.weights c n ∧ defect c a n ≤ ε * Renorm.weights c n

public theorem flexible_iff (s : InfiniteReturns c) : Flexible c ↔ Coherent c := by
  constructor
  · intro v
    rw [← vanishing]
    by_contra g
    have y := lt_of_le_of_ne (optimal_range c).1 (Ne.symm g)
    obtain ⟨B,u⟩ := v _ (half_pos y)
    obtain ⟨n,w,a,h,b⟩ := ((simultaneous s (half_lt_self y) B).and_eventually u).exists
    exact (w a h).not_ge b
  intro h ε u
  obtain ⟨R,_,a,v,w⟩ := h ε u
  exact ⟨R,Eventually.of_forall fun n ↦ ⟨a,bound_mean c v _,w n⟩⟩

open Renorm.Visits.Punctures.Contacts Ramified.Landing.FullPull.Gap

public theorem clearance (s : InfiniteReturns c) (h : Flexible c) (b : 1 ≤ B) (A : ℝ) :
    ∃ d > 0, ∀ {k n : ℕ}, Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      A * ‖critical k c‖ ^ 2 < Renorm.weights c n * proximity c n :=
  Intervals.clearance s ((Intervals.criterion s).mp (of_single ((flexible_iff s).mp h))) b A
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
