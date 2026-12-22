module

public import MandelbrotArea.FoldResidueMinimum
import Mathlib.Tactic.TFAE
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
# Coverage or a collapse of separation relative to the preceding radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

/-- The obstruction quantifies over every larger period of a level,
with no nesting or choice of charts in the inequality. -/
@[expose] public def Collapse (c : ℂ) :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ q in atTop, HasLevel c q ∧
    ∀ p > q, HasLevel c p → separation c p < ε*(radius c q)^k

public theorem collapse (s : InfiniteReturns c) (L' : 1 < L) (g : ¬Ceiling c L) :
    Collapse c := by
  intro k ε e
  have b (δ : ℝ) (d : 0 < δ) : ¬ Tail c k δ := fun h ↦ g (ceilings s d h L')
  refine (obstruction s b e).mono ?_
  rintro q ⟨⟨U,V,h⟩,T⟩
  refine ⟨⟨U,V,h⟩,?_⟩
  rintro p t ⟨W,Y,H⟩
  exact T _ (radius_attained s h.period).2.1 p t W Y H _ (separation_attained s H).2.1

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator
open Ramified.Landing.FullPull.Gap Punctures.Contacts

public theorem coverage_or_collapse (s : InfiniteReturns c)
    (b : 1 ≤ B) (d : 0 < δ) (l : 1 < L)
    (w : ∃ᶠ j in atTop, Shielded c j B ∧ ∃ n, L^(n-j)*‖critical j c‖ ≤ A ∧
      (1+δ)*proximity c n ≤ proximity c j) : Ample c ∨ Collapse c := by
  by_cases t : Ceiling c L
  · obtain ⟨_,u,H⟩ := t.from_zero
    exact Or.inl (WeakReturn.forward_coverage s b d l (zero_le_one.trans u) H w)
  exact Or.inr (collapse s l t)
end FoldResidue
end
end MandelbrotArea.Periods
