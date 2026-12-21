module

public import MandelbrotArea.SurgeryNoAtomCyclic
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
# At most one nonzero coefficient per long window
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


@[expose] public def test (b a : ℤ → ℂ) (n : ℕ) :=
  ∑' t : ℤ, b t * a (t+n)

/-- Put the largest entry at the origin. In a window of length d at most
one index can have a nonzero value after convolution. -/
public lemma window (h : Summable b) (d : ℕ) :
    ∃ a : ℤ → ℂ, a 0 = 1 ∧ (∀ t, ‖a t‖ ≤ 1) ∧
      ∀ n m : ℕ, n < m → m ≤ d → test b a n = 0 ∨ test b a m = 0 := by
  obtain ⟨v,l,o,p,g⟩ := cyclic (d:=d+1) h
  let a : ℤ → ℂ := fun t ↦ v (t+l)
  refine ⟨a,by simpa [a] using o,fun t ↦ p _,?_⟩
  have r (i : ℕ) (u : (i:ZMod (d+1)) + l ≠ 0) : test b a i = 0 := by
    simpa [test,a,add_assoc] using g _ u
  intro n m j k
  by_cases u : (n:ZMod (d+1)) + l = 0
  · refine .inr (r _ fun y ↦ j.ne ?_)
    have eq := congrArg ZMod.val (add_right_cancel (u.trans y.symm))
    rwa [ZMod.val_natCast_of_lt (by omega : n < d+1),
      ZMod.val_natCast_of_lt (by omega : m < d+1)] at eq
  exact .inl (r _ u)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
