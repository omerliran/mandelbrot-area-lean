module

public import MandelbrotArea.SurgeryRootFloorShiftPath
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

/-!
# A summable complex solution on the two-sided orbit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

public lemma Past.coeff_step (H : Past c x Z) (s : InfiniteReturns c)
    (h : ¬Light c x) (t : ℤ) :
    coeff c x Z t = 2*path c x Z t*coeff c x Z (t+1) := by
  rcases by_side t with ⟨n,rfl⟩|⟨n,rfl⟩
  · have u : 2*point c x n ≠ 0 :=
      left_ne_zero_of_mul (show 2*point c x n*mulAt c x n ≠ 0 by
        rw [← mulAt_step]; exact heavy_regular s h _)
    rw [← Nat.cast_add_one,coeff_pos,coeff_pos,path_pos,mulAt_step,mul_inv,
      ← mul_assoc,mul_inv_cancel₀ u,one_mul]
  rw [show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega,H.path_neg,coeff_neg,coeff_neg,
    NeutralCycle.weight_add,show point c (Z (n+1)) 1 = Z n from H.moves n,
    mulAt_step,show point c (Z (n+1)) 0 = Z (n+1) from rfl,
    show mulAt c (Z (n+1)) 0 = 1 from rfl,mul_one,mul_comm]

public lemma Past.coeff_sum (H : Past c x Z) (s : InfiniteReturns c)
    (h : ¬Light c x) : Summable (coeff c x Z) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · apply Summable.of_norm
    simpa only [coeff_pos,norm_inv] using heavy_summable s h
  apply Summable.of_norm
  simpa only [coeff_neg] using H.finite

public lemma Past.to_point (H : Past c x Z) (n : ℕ) :
    point c (Z n) n = x := by
  induction n with
  | zero => exact H.base
  | succ n ih =>
    rw [point,iterate_succ_apply,H.moves]
    exact ih

public lemma Past.simple (H : Past c x Z) (s : InfiniteReturns c)
    (t : ℤ) (v : t ≠ 0) : path c x Z t ≠ x := by
  rcases by_side t with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [path_pos]
    exact no_periodic s (H.base ▸ H.stays 0) (by omega)
  rw [H.path_neg]
  intro j
  exact no_periodic s (H.stays (n+1)) (Nat.succ_pos n) ((H.to_point _).trans j.symm)

end
end MandelbrotArea.Periods.Surgery.RootFloor
