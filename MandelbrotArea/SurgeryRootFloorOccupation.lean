module

public import MandelbrotArea.SurgeryRootFloorSample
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
# Bounding visits by the mass at the first precritical cutoff
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {b : ℕ → ℝ} {S T : ℝ}

public theorem Sample.mass (h : Sample c m r) (s : c ∉ attracting)
    (v : ‖critical i c‖ ≤ r) :
    ‖dyn c (i+1)‖⁻¹ * weights c m ≤
      2*(∑ k ∈ Finset.range (m+1), ‖dyn c (k+(i+1))‖⁻¹) := by
  let I := Finset.range (m+1)
  let f := fun k ↦ ‖dyn c (i+1)‖ * ‖dyn c (k+(i+1))‖⁻¹
  have D : weights c m - ∑ k ∈ I, f k ≤ weights c m / 2 := by
    apply le_trans _ (h.copy v)
    rw [weights,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro k _
    have j := norm_sub_norm_le ((dyn c k)⁻¹)
      (dyn c (i+1)*(dyn c (k+(i+1)))⁻¹)
    rw [norm_inv,norm_mul,norm_inv,norm_sub_rev] at j
    exact j
  unfold f I at D
  rw [← Finset.mul_sum] at D
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero)]
  linarith only [D]

/-- The disjoint copies occupy a subset of the full orbit segment. -/
public theorem Sample.occupation {I : Finset ℕ} (H : Sample c m r)
    (s : c ∉ attracting) (b : ‖critical n c‖ ≤ r)
    (a : ∀ i ∈ I, i < n ∧ ‖critical i c‖ ≤ r) :
    (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹)*weights c m ≤ 2*weights c n := by
  let U := I ×ˢ Finset.range (m+1)
  let f := fun u : ℕ × ℕ ↦ u.2 + (u.1+1)
  have mem (u : ℕ × ℕ) (h : u ∈ U) : u.1 ∈ I ∧ u.2 ≤ m := by
    unfold U at h
    rw [Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff] at h
    exact h
  have D : U.image f ⊆ Finset.range (n+1) := by
    intro x y
    obtain ⟨u,t,rfl⟩ := Finset.mem_image.mp y
    obtain ⟨l,k⟩ := mem _ t
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.add_le_add_right k (u.1+1)).trans (H.gap (a _ l).2 b (a _ l).1)))
  have F : InjOn f U := by
    intro x y z t e
    obtain ⟨u,v⟩ := mem x y
    obtain ⟨w,h⟩ := mem z t
    unfold f at e
    rcases lt_trichotomy x.1 z.1 with l|l|l
    · have := H.gap (a _ u).2 (a _ w).2 l
      omega
    · exact Prod.ext l (by omega)
    have := H.gap (a _ w).2 (a _ u).2 l
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i ↦ ‖dyn c i‖⁻¹) D
      (fun _ _ _ ↦ by positivity)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.sum_image F]
  unfold U f
  rw [Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i u
  exact H.mass s (a _ u).2

end
end MandelbrotArea.Periods.Surgery.RootFloor
