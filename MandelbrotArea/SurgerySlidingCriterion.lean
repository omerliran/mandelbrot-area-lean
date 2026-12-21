module

public import MandelbrotArea.SurgerySlidingWindow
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
# One length at each tolerance suffices for uniform cancellation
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

@[expose] public def SomeLength (c : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
    ∀ᶠ n in atTop, windows c m n ≤ m * (ε * Renorm.weights c n)

@[expose] public def Uniform (c : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n,
    windows c m n ≤ m * (ε * Renorm.weights c n)

public theorem coherent_of_length (s : InfiniteReturns c) (h : SomeLength c) : Coherent c := by
  by_contra f
  obtain ⟨δ,e,u⟩ := joint s f
  obtain ⟨m,v,w⟩ := h _ (half_pos e)
  have a : (0:ℝ) < m := by exact_mod_cast v
  have d := u (predicted c m) (m * (δ/2)) (by positivity) (by
    simpa only [formula s,mul_assoc] using w)
  rw [Complex.norm_natCast,mul_comm] at d
  exact (mul_lt_mul_of_pos_left (half_lt_self e) a).not_ge d

public theorem equivalence (s : InfiniteReturns c) : SomeLength c ↔ Uniform c := by
  constructor
  · intro h ε u
    simpa only [formula s] using uniform s (coherent_of_length s h) u
  intro h ε u
  obtain ⟨m,v,w⟩ := ((eventually_gt_atTop 0).and (h ε u)).exists
  exact ⟨m,v,Eventually.of_forall w⟩

public theorem criterion (s : InfiniteReturns c) : Coherent c ↔ SomeLength c := by
  refine ⟨fun h ↦ (equivalence s).mpr ?_,coherent_of_length s⟩
  intro ε e
  simpa only [formula s] using uniform s h e
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
