module

public import MandelbrotArea.SurgeryRootFloorPointSample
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
# Bounding mass before the last visit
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

/-- Sum the disjoint forward copies before the last visit. -/
public theorem AtSample.occupation (H : AtSample c x m r)
    (b : dist (critical n c) x ≤ r)
    (a : ∀ i ∈ I, i < n ∧ dist (critical i c) x ≤ r) :
    (∑ i ∈ I, ‖dyn c i‖⁻¹)*from_point c x m ≤ 2*weights c n := by
  let U := I ×ˢ Finset.range (m+1)
  let f := fun u : ℕ × ℕ ↦ u.2 + u.1
  have mem (u : ℕ × ℕ) (h : u ∈ U) : u.1 ∈ I ∧ u.2 ≤ m := by
    unfold U at h
    rw [Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff] at h
    exact h
  have D : U.image f ⊆ Finset.range (n+1) := by
    intro y z
    obtain ⟨u,t,rfl⟩ := Finset.mem_image.mp z
    obtain ⟨l,k⟩ := mem _ t
    have e := H.gap (a _ l).2 b (a _ l).1
    exact Finset.mem_range.mpr (by unfold f;omega)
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
  exact Finset.sum_le_sum fun _ l ↦ H.copy (a _ l).2

end
end MandelbrotArea.Periods.Surgery.RootFloor
