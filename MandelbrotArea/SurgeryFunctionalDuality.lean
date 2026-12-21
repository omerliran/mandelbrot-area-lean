module

public import MandelbrotArea.SurgeryFunctionalResidual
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
# Dual criterion and recovery of all initial horizons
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

public lemma exclude (h : Late c) {L : Dual} (e : 0 < δ) (v : Invariant c δ L) :
    False := by
  obtain ⟨a,u,g⟩ := h _ (half_pos e)
  exact (half_lt_self e).not_ge (obstruction e v u (half_pos e).le g)

public theorem duality (s : InfiniteReturns c) :
    ¬Coherent c ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ L, Invariant c δ L := by
  constructor
  · intro h
    obtain ⟨δ,e,_,_,L,_,_,v⟩ := realize s h
    exact ⟨δ,e,L,v⟩
  · rintro ⟨δ,e,L,v⟩ b
    exact exclude (late b) e v

public theorem eventually_iff (s : InfiniteReturns c) : Late c ↔ Coherent c := by
  refine ⟨fun h ↦ ?_,late⟩
  by_contra f
  obtain ⟨δ,e,L,v⟩ := (duality s).mp f
  exact exclude h e v

open Renorm.Visits.Punctures.Contacts Ramified.Landing.FullPull.Gap

public theorem early_clearance (s : InfiniteReturns c) (h : Late c) (b : 1 ≤ B) (A : ℝ) :
    ∃ d > 0, ∀ {k n : ℕ}, Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      A * ‖critical k c‖ ^ 2 < Renorm.weights c n * proximity c n :=
  Intervals.clearance s ((criterion s).mp (of_single ((eventually_iff s).mp h))) b A
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
