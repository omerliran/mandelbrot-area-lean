module

public import MandelbrotArea.SurgerySlidingUniform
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
# The sliding sum identity for the derivative of every orbit segment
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

/-- The shift sum multiplied by the inverse derivative at its right end
is precisely a sliding sum of the reciprocal derivatives. -/
public lemma window (s : InfiniteReturns c) (i m : ℕ) :
    (dyn c i)⁻¹ * steps c 1 m i =
    partialSum c (i+1) - partialSum c (i+1-m) := by
  induction m generalizing i with
  | zero => simp [steps]
  | succ m ih =>
    rw [steps,Pi.add_apply,Pi.one_apply,mul_add,mul_one]
    cases i with
    | zero => simp [transfer,partialSum]
    | succ i =>
      rw [transferred s,ih,Nat.succ_sub_succ_eq_sub,partialSum_step (i:=i+1)]
      ring

@[expose] public def windows (c : ℂ) (m n : ℕ) :=
  ∑ i ∈ Finset.range (n+1),
    ‖partialSum c (i+1) - partialSum c (i+1-m)‖

public lemma formula (s : InfiniteReturns c) (m n : ℕ) :
    costSum c (steps c 1 m) n = windows c m n := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← window s,norm_mul,norm_inv,mul_comm]
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
