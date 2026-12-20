module

public import MandelbrotArea.SurgeryRootFloorShiftNonzero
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
# A single trajectory for all concentration points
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

variable {Y : ℕ → ℂ}

/-- If one point has positive limiting mass, every other such
point belongs to the very same two-sided trajectory. There is
no need to compare the sequences of cutoffs witnessing the masses. -/
public theorem Past.all_heavy (H : Past c x Z) (s : InfiniteReturns c)
    (h : ¬Light c x) (w : ¬Light c y) : y ∈ range (path c x Z) := by
  by_contra t
  obtain ⟨Y,F⟩ := heavy_past s w
  let A := ∑' t, coeff c x Z t
  let D := ∑' t, coeff c y Y t
  let U : ℤ ⊕ ℤ → ℂ := Sum.elim (path c y Y) (path c x Z)
  let B : ℤ ⊕ ℤ → ℂ :=
    Sum.elim (fun t ↦ A*coeff c y Y t) (fun t ↦ (-D)*coeff c x Z t)
  let g := Equiv.sumCongr (Equiv.addRight (1:ℤ)) (Equiv.addRight (1:ℤ))
  let e := Equiv.natSumNatEquivNat.symm.trans
    (Equiv.sumCongr Equiv.intEquivNat.symm Equiv.intEquivNat.symm)
  have m : HasSum B (A*D+(-D)*A) :=
    HasSum.sum (f:=B) ((F.coeff_sum s w).hasSum.mul_left A)
      ((H.coeff_sum s h).hasSum.mul_left (-D))
  rw [show A*D+(-D)*A = 0 by ring] at m
  have E (i) (k : ℕ) : ‖(quad c)^[k] (U i)‖ ≤ 2 := by
    cases i with
    | inl j => exact F.inside s j k
    | inr j => exact H.inside s j k
  have V (i) : U (g i) = quad c (U i) := by
    cases i with
    | inl j => exact F.path_step j
    | inr j => exact H.path_step j
  have W (i) : B i = 2*U i*B (g i) := by
    cases i with
    | inl j =>
      change A*coeff c y Y j = 2*path c y Y j*(A*coeff c y Y (j+1))
      rw [F.coeff_step s w j,mul_left_comm]
    | inr j =>
      change -D*coeff c x Z j = 2*path c x Z j*(-D*coeff c x Z (j+1))
      rw [H.coeff_step s h j,mul_left_comm]
  have q := (shift_atom s.exceptional_mem.1 e U B E m g V W (heavy_visible s w)).tsum_eq
  rw [tsum_eq_single (Sum.inl 0)] at q
  · change (if path c y Y 0 = y then A*coeff c y Y 0 else 0) = 0 at q
    rw [path_zero,ite_eq_left rfl,coeff_zero,mul_one] at q
    exact H.nonzero s h q
  intro i b
  apply ite_eq_right
  cases i with
  | inl j => exact F.simple s j (fun r ↦ b (congrArg Sum.inl r))
  | inr j => exact fun r ↦ t ⟨j,r⟩

public theorem heavy_countable (s : InfiniteReturns c) :
    {x | ¬Light c x}.Countable := by
  rcases ({x | ¬Light c x} : Set ℂ).eq_empty_or_nonempty with e|⟨x,h⟩
  · rw [e]
    exact countable_empty
  obtain ⟨Z,H⟩ := heavy_past s h
  exact (countable_range (path c x Z)).mono fun _ w ↦ H.all_heavy s h w

end
end MandelbrotArea.Periods.Surgery.RootFloor
