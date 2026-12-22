module

public import MandelbrotArea.OrbitFoldIterate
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Near-opposites are necessary for fast drops without coverage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator
open Ramified.Landing.FullPull.Gap Punctures.Contacts

public lemma Ceiling.from_zero (t : Ceiling c L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i : ℕ, ‖dyn c i‖ ≤ K*L^i := by
  obtain ⟨K,b,H⟩ := t
  exact ⟨K,b,fun i ↦ by simpa [show dyn c 0 = 1 from rfl] using H 0 i⟩

public theorem coverage (s : InfiniteReturns c) (z : Tail c k ε) (p : 0 < ε)
    (b : 1 ≤ B) (d : 0 < δ) (l : 1 < L)
    (w : ∃ᶠ j in atTop, Shielded c j B ∧ ∃ n, L^(n-j)*‖critical j c‖ ≤ A ∧
      (1+δ)*proximity c n ≤ proximity c j) : Ample c := by
  obtain ⟨_,u,H⟩ := (ceilings s p z l).from_zero
  exact WeakReturn.forward_coverage s b d l (zero_le_one.trans u) H w

/-- For every power and coefficient, one fixed positive lag realizes
arbitrarily late violations of that power bound. -/
public theorem collisions (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (d : 0 < δ) (l : 1 < L)
    (w : ∃ᶠ j in atTop, Shielded c j B ∧ ∃ n, L^(n-j)*‖critical j c‖ ≤ A ∧
      (1+δ)*proximity c n ≤ proximity c j) (k : ℕ) (p : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∃ᶠ i in atTop,
      ‖critical i c+critical (i+q) c‖ < ε*‖critical i c‖^k := by
  have X : ¬Tail c k ε := fun z ↦ h (coverage s z p b d l w)
  unfold Tail at X
  push Not at X
  exact X
end OrbitFold
end
end MandelbrotArea.Periods
