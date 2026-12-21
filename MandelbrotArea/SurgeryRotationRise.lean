module

public import MandelbrotArea.SurgeryRotationCancellation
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
# A periodic trace test for small normalized returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase

variable {c t x y z w : ℂ} {n i j k m q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


open Renorm.Visits.Punctures.Contacts Ramified.Landing.FullPull.Gap

/-- A bounded real trace along some sequence of levels forces all
late shielded returns into the large normalized mass regime. -/
public theorem big (s : InfiniteReturns c)
    (h : ∀ L : ℕ, ∃ q ≥ L, ∃ U V, Level c q U V ∧ realTrace c q ≤ R)
    (b : 1 ≤ B) (a : 0 < A) :
    ∀ᶠ n in atTop, Shielded c n B →
      A * ‖critical n c‖^2 < Renorm.weights c n * proximity c n := by
  obtain ⟨δ,p,J⟩ := noncancellation b a
  filter_upwards [Phase.cancellation s h p] with n u v
  by_contra! g
  obtain ⟨i,d,t⟩ := J s.exceptional_mem.2 v g
  exact t.not_ge (u i d)

/-- If a bounded normalized mass recurs at shielded times, the
real off-multiple traces grow along all levels. -/
public theorem rise (s : InfiniteReturns c) (b : 1 ≤ B) (a : 0 < A)
    (j : ∃ᶠ n in atTop, Shielded c n B ∧
      Renorm.weights c n * proximity c n ≤ A * ‖critical n c‖^2) (R : ℝ) :
    ∃ L : ℕ, ∀ q ≥ L, ∀ U V, Level c q U V → R < realTrace c q := by
  by_contra! h
  obtain ⟨_,⟨d,t⟩,v⟩ := (j.and_eventually (big s h b a)).exists
  exact (v d).not_ge t
end Phase

end
end MandelbrotArea.Periods.Susceptibility
