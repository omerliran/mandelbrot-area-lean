module

public import MandelbrotArea.SurgeryRootFloorShiftLocus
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
# Transporting local upper bounds without loss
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

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

variable {α β γ : ℝ} {J : Finset ℤ}

public lemma heavy_ne (s : InfiniteReturns c) (h : ¬Light c x) : x ≠ 0 :=
  fun l ↦ h (orbit_relation s (i:=0) (j:=0) l)

public lemma heavy_opposite (s : InfiniteReturns c) (h : ¬Light c x) : Light c (-x) := by
  by_contra k
  obtain ⟨Z,H⟩ := heavy_past s h
  obtain ⟨i,v⟩ := H.all_heavy s h k
  have l : path c x Z (i+1) = path c x Z (0+1) := by
    rw [H.path_step,H.path_step,path_zero,v]
    simp [quad]
  have g := add_right_cancel (H.injective s l)
  rw [g,path_zero] at v
  exact heavy_ne s h (by linear_combination v/2)

public lemma heavy_iterate (s : InfiniteReturns c) (h : ¬Light c x) (i : ℕ) :
    ¬Light c (point c x i) := fun t ↦ h (Light.pull s i t)

/-- A local upper bound propagates along the unique trajectory with
exactly the reciprocal derivative factor. -/
public theorem MassBound.along (s : InfiniteReturns c) (h : ¬Light c x)
    (f : MassBound c x A) (p : 0 < A) (i : ℕ) :
    MassBound c (point c x i) (A*‖mulAt c x i‖⁻¹) := by
  induction i with
  | zero => simpa only [show point c x 0 = x from rfl,show mulAt c x 0 = 1 from rfl,norm_one,inv_one,mul_one] using f
  | succ i ih =>
    have l := heavy_iterate s h i
    have v := norm_pos_iff.mpr (heavy_regular s h i)
    have U := ih.forward s (heavy_opposite s l) (heavy_ne s l) (by positivity)
    rw [point_step,mulAt_step,norm_mul,norm_mul,Complex.norm_ofNat,
      mul_inv,← mul_assoc,mul_right_comm,← div_eq_mul_inv]
    exact U

end
end MandelbrotArea.Periods.Surgery.RootFloor
