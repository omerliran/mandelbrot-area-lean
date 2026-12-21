module

public import MandelbrotArea.SurgeryNoAtomRatio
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
# A limiting trajectory for isolated times with large weight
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


/-- A full orbit in the postcritical set with the derivative recurrence.
Some of the weights may a priori be zero. -/
public structure Bilateral (c : ℂ) (u b : ℤ → ℂ) : Prop where
  inside : ∀ t, u t ∈ orbitSet c
  step : ∀ t, u (t+1) = quad c (u t)
  factor : ∀ t, b t = 2*u t*b (t+1)
  unit : b 0 = 1
  finite : Summable b

public lemma Bilateral.move (H : Bilateral c u b) (t : ℤ) (n : ℕ) :
    u (t+n) = point c (u t) n := by
  induction n with
  | zero => simp [point]
  | succ n ih => rw [Nat.cast_add_one,← add_assoc,H.step,ih,point_step]

public lemma Bilateral.chain (H : Bilateral c u b) (t : ℤ) (n : ℕ) :
    b t = mulAt c (u t) n * b (t+n) := by
  induction n with
  | zero => simp [mulAt,orbit]
  | succ n ih =>
    rw [Nat.cast_add_one,← add_assoc,mulAt_step,← H.move]
    calc
      _ = _ := ih
      _ = _ := by rw [H.factor (t+n)]; ring

public lemma Bilateral.forward (H : Bilateral c u b) (p : b t ≠ 0) :
    Summable fun i ↦ ‖mulAt c (u t) i‖⁻¹ := by
  have g : Injective (fun i : ℕ ↦ t+(i:ℤ)) := fun _ _ v ↦ Int.ofNat_inj.mp (add_left_cancel v)
  refine ((H.finite.norm.comp_injective g).div_const ‖b t‖).congr ?_
  intro i
  have E := congrArg norm (H.chain t i)
  rw [norm_mul] at E
  change ‖b (t+i)‖ / ‖b t‖ = _
  have d := right_ne_zero_of_mul (show mulAt c (u t) i*b (t+i) ≠ 0 from
    (H.chain t i).symm ▸ p)
  rw [E,div_mul_eq_div_div_swap,div_self (norm_pos_iff.mpr d).ne',one_div]
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
