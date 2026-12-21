module

public import MandelbrotArea.SurgerySlidingCriterion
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
# An explicit bounded trial from every window length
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

/-- Before normalization, the response is the sum of all shorter shift sums. -/
@[expose] public def trialSum (c : ℂ) : ℕ → (ℕ → ℂ)
  | 0 => 0
  | m+1 => trialSum c m + steps c 1 m

@[expose] public def trialMean (c : ℂ) (m : ℕ) := (m:ℂ)⁻¹ • trialSum c m

public lemma transfer_zero (c : ℂ) : transfer c 0 = 0 := by
  funext i
  cases i <;> simp [transfer]

public lemma transfer_scale (c z : ℂ) (a : ℕ → ℂ) :
    transfer c (z • a) = z • transfer c a := by
  funext i
  cases i <;> simp [transfer,mul_left_comm]

public lemma limited_steps (s : InfiniteReturns c) (m : ℕ) : Limited (steps c 1 m) := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simp [steps]⟩
  | succ m ih =>
    rw [steps]
    exact limited_add limited_one (transfer_limit s ih)

public lemma limited_trial (s : InfiniteReturns c) (m : ℕ) : Limited (trialMean c m) := by
  apply limited_mul (m:ℂ)⁻¹
  induction m with
  | zero => exact ⟨0,le_rfl,by simp [trialSum]⟩
  | succ m ih =>
    rw [trialSum]
    exact limited_add ih (limited_steps s m)

public lemma trial_id (c : ℂ) (m : ℕ) :
    transfer c (trialSum c m) + (m:ℂ) • (1 : ℕ → ℂ) - trialSum c m = steps c 1 m := by
  induction m with
  | zero => simp [steps,trialSum,transfer_zero]
  | succ m ih =>
    rw [trialSum,transfer_add,Nat.cast_succ,add_smul,one_smul,steps]
    have e := congrArg (fun f : ℕ → ℂ ↦ f + (1 + transfer c (steps c 1 m) - steps c 1 m)) ih
    convert e using 1 <;> abel
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
