module

public import MandelbrotArea.SurgeryRootFloorSimultaneous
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
# The actual inverse mass suffices at every nearest center
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

/-- A single absolute factor times the actual inverse-derivative sum
suffices, even though different lifts can take place at different points. -/
public theorem lift_weight :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c a : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → Clear c n r → K*weights c n*dist c a < r^2/2 →
      ∃ w, (quad c)^[n] w = critical n a ∧ dist w c ≤ K*weights c n*dist c a := by
  obtain ⟨K,u,H⟩ := simultaneous
  refine ⟨K,u,?_⟩
  intro c a n r s h e
  obtain ⟨b,t,G,V⟩ := H s h
  have P := mul_le_mul_of_nonneg_right V (dist_nonneg (x:=c) (y:=a))
  obtain ⟨w,W,M⟩ := orbit_endpoint G t (P.trans_lt e)
  exact ⟨w,W,M.trans P⟩

public theorem center_weight :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c a : ℂ} {n : ℕ}, c ∉ attracting → critical n a = 0 →
      ∃ z ∈ zeros c n, dist z c ≤ K*weights c n*dist c a := by
  obtain ⟨A,t,G⟩ := lift_weight
  refine ⟨LastDisk.width*(4*A),one_le_mul_of_one_le_of_one_le width_one
    (show 1 ≤ 4*A by linarith only [t]),?_⟩
  intro c a n s e
  have E : 0 < dist c a := dist_pos.mpr (fun u ↦ LocalSize.no_zero s n (u.symm ▸ e))
  let D := A*weights c n*dist c a
  have p : 0 < D := mul_pos (mul_pos (one_pos.trans_le t) (weights_pos c n)) E
  let r := Real.sqrt (4*D)
  have u : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have q : r^2 = 4*D := Real.sq_sqrt (by positivity)
  have M : LastDisk.width*(4*A)*weights c n*dist c a = LastDisk.width*r^2 := by
    rw [q]
    unfold D
    ring
  rw [M]
  by_cases H : Clear c n r
  · obtain ⟨w,W,F⟩ := G (a:=a) s H (show D < r^2/2 by linarith only [q,p])
    refine ⟨w,⟨n,le_rfl,W.trans e⟩,F.trans ?_⟩
    exact (show D ≤ r^2 by linarith only [p,q]).trans
      (le_mul_of_one_le_left (sq_nonneg r) width_one)
  by_contra! P
  exact H ⟨u,fun i l z Z ↦ P z ⟨i,l.le,Z⟩⟩

/-- No record time, shielding assumption, or distance drop. -/
public theorem weight_compare :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ n : ℕ,
      ∃ z ∈ zeros c n, dist z c ≤ K*weights c n*proximity c n := by
  obtain ⟨K,t,F⟩ := center_weight
  refine ⟨K,t,?_⟩
  intro c s n
  let U := closest c n
  have l : period U-1 ≤ n := Nat.sub_le_iff_le_add.mpr (closest_spec c n).1
  obtain ⟨z,⟨i,I,e⟩,q⟩ := F s (central_hit U).hit
  exact ⟨z,⟨i,I.trans l,e⟩,q.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weights_mono c l) (zero_le_one.trans t)) dist_nonneg)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
