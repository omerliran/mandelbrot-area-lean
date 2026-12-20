module

public import MandelbrotArea.SurgeryRootFloorPrices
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
# From every nearby center to a nearby precritical point
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

/-- At every parameter root there is a precritical point of at most
the same depth in the original plane. No gap or return-scale
condition is imposed on the parameter root. -/
public theorem precritical :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c a : ℂ} {n : ℕ} {b : ℕ → ℝ},
      c ∉ attracting → Prices c n b → critical n a = 0 →
      ∃ z ∈ zeros c n, dist z c ≤ K*(∑ i ∈ Finset.range (n+1), b i)*dist c a := by
  obtain ⟨A,t,G⟩ := transport
  refine ⟨LastDisk.width*(2*A),one_le_mul_of_one_le_of_one_le width_one
    (show 1 ≤ 2*A by linarith only [t]),?_⟩
  intro c a n b s h e
  have E : 0 < dist c a := dist_pos.mpr (fun u ↦ LocalSize.no_zero s n (u.symm ▸ e))
  let D := A*(∑ i ∈ Finset.range (n+1), b i)*dist c a
  have p : 0 < D := mul_pos (mul_pos (one_pos.trans_le t) h.pos) E
  let r := Real.sqrt (2*D)
  have u : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have q : r^2 = 2*D := Real.sq_sqrt (by positivity)
  have M : LastDisk.width*(2*A)*(∑ i ∈ Finset.range (n+1), b i)*dist c a = LastDisk.width*r^2 := by
    rw [q]
    unfold D
    ring
  rw [M]
  by_cases H : Clear c n r
  · obtain ⟨w,W,F⟩ := G (a:=a) s H h
      (show D < r^2 by linarith only [q,p])
    refine ⟨w,⟨n,le_rfl,W.trans e⟩,F.trans ?_⟩
    exact (show D ≤ r^2 by linarith only [p,q]).trans
      (le_mul_of_one_le_left (sq_nonneg r) width_one)
  by_contra! P
  exact H ⟨u,fun i l z Z ↦ P z ⟨i,l.le,Z⟩⟩

/-- Apply the comparison to a closest center. Its period can be smaller
than the cutoff, even when the distance has not changed for many steps. -/
public theorem distance_compare :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {b : ℕ → ℝ},
      c ∉ attracting → Prices c n b →
      ∃ z ∈ zeros c n, dist z c ≤ K*(∑ i ∈ Finset.range (n+1), b i)*proximity c n := by
  obtain ⟨K,t,F⟩ := precritical
  refine ⟨K,t,?_⟩
  intro c n b s h
  let U := closest c n
  have l : period U-1 ≤ n := Nat.sub_le_iff_le_add.mpr (closest_spec c n).1
  obtain ⟨z,⟨i,I,e⟩,q⟩ := F s (h.mono l) (central_hit U).hit
  exact ⟨z,⟨i,I.trans l,e⟩,q.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.sum l) (zero_le_one.trans t)) dist_nonneg)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
