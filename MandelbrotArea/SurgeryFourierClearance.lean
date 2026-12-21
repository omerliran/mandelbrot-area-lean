module

public import MandelbrotArea.SurgeryFourierDiffuse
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
# Consequences for the distance from earlier centers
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


namespace Spectrum
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def Large (c : ℂ) :=
  ∀ K : ℝ, 0 < K → ∃ (q : ℕ) (U V : Set ℂ) (t : ℂ),
    Level c q U V ∧ IsPrimitiveRoot t q ∧ ∃ (z : ℕ → ℂ) (r : ℕ → ℝ),
    (∀ j, 0 < r j) ∧ (∀ i, ‖critical i c - z (i%q)‖ ≤ r (i%q)) ∧
    K < diskCost c t q z r

public theorem approximate (s : InfiniteReturns c) (h : Large c) : Coherent c := by
  by_contra f
  obtain ⟨K,e,H⟩ := disk_bound s f
  obtain ⟨q,U,V,t,v,p,z,r,a,b,u⟩ := h K e
  exact u.not_ge (H v p z r a b)

open Renorm.Visits.Punctures.Contacts Ramified.Landing.FullPull.Gap

public theorem shielded_lower (s : InfiniteReturns c) (h : Large c)
    (b : 1 ≤ B) (A : ℝ) :
    ∃ d > 0, ∀ {k n : ℕ}, Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      A * ‖critical k c‖ ^ 2 < Renorm.weights c n * proximity c n :=
  Intervals.clearance s ((criterion s).mp (of_single (approximate s h))) b A
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
