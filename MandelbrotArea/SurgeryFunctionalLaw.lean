module

public import MandelbrotArea.SurgeryFunctionalError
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
# An invariant functional with a weighted tail bound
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

/-- Estimates are required only on admissible sequences. -/
public structure Invariant (c : ℂ) (δ : ℝ) (L : Dual) : Prop where
  one : L 1 = 1
  fixed : ∀ {a}, Limited a → L (transfer c a) = L a
  dominated : ∀ {a R}, 0 ≤ R →
    (∀ᶠ n in atTop, costSum c a n ≤ R * Renorm.weights c n) → ‖L a‖ ≤ R/δ

@[expose] public def Realizes (c : ℂ) (N : ℕ → ℕ) (S : ℕ → Finset (ℕ × ℕ))
    (L : Dual) :=
  ∀ a, Admissible c a → Tendsto (fun n ↦ action c (S n) (N n) a) tailFilter (𝓝 (L a))

public theorem law (s : InfiniteReturns c) (e : 0 < δ) (h : Witness c δ N S)
    {L : Dual} (v : Realizes c N S L) : Invariant c δ L := by
  constructor
  · apply tendsto_nhds_unique (v 1 (admissible_of_limited c limited_one))
    simp only [action_one e h,tendsto_const_nhds]
  · intro a g
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique ((v _ (admissible_of_limited c (transfer_limit s g))).sub (v _ (admissible_of_limited c g)))
    exact (transfer_zero s e h g).mono_left (Ultrafilter.of_le _)
  · intro a R y b
    apply le_of_tendsto (v a ⟨R,b⟩).norm
    filter_upwards [(h.late.eventually b).filter_mono (Ultrafilter.of_le _)] with n g
    exact action_bound e h g y

public theorem realize (s : InfiniteReturns c) (h : ¬Coherent c) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ N S L, Witness c δ N S ∧ Realizes c N S L ∧ Invariant c δ L := by
  obtain ⟨δ,e,N,S,g⟩ := witness s (fun y ↦ h (Intervals.single s y))
  obtain ⟨L,b⟩ := linear_limit e g
  exact ⟨δ,e,N,S,L,g,b,law s e g b⟩
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
