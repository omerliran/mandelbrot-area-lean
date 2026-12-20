module

public import MandelbrotArea.SurgeryRootFloorPointSummable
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
# The relative mass of the past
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

/-- Weights of the finite past, relative to the mass at the current time. -/
@[expose] public def pastCost (c : ℂ) (z : ℕ → ℂ) (m : ℕ) :=
  ∑ j ∈ Finset.range (m+1), ‖mulAt c (z j) j‖

@[expose] public def recent (c : ℂ) (i j : ℕ) := critical (i-j) c

public lemma past_weight (s : InfiniteReturns c) (l : m ≤ i) :
    ‖dyn c i‖⁻¹ * pastCost c (recent c i) m =
    ∑ j ∈ Finset.range (m+1), ‖dyn c (i-j)‖⁻¹ := by
  rw [pastCost,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j u
  have a := Finset.mem_range.mp u
  have g := Visits.chain_rule (c:=c) (Nat.sub_le i j)
  rw [show i-(i-j)=j by omega] at g
  have e := congrArg norm g
  rw [norm_mul] at e
  unfold recent
  rw [inv_mul_eq_div,← one_div,div_eq_div_iff (norm_ne_zero_iff.mpr (s.nonzero i))
    (norm_ne_zero_iff.mpr (s.nonzero (i-j))),one_mul]
  exact e.symm

/-- The pasts of separated visits are disjoint even when the
last visit is exactly at the cutoff. -/
public theorem AtSample.past (H : AtSample c x m r) (s : InfiniteReturns c)
    (a : ∀ i ∈ I, m ≤ i ∧ i ≤ n ∧ dist (critical i c) x ≤ r) :
    (∑ i ∈ I, ‖dyn c i‖⁻¹ * pastCost c (recent c i) m) ≤ weights c n := by
  let U := I ×ˢ Finset.range (m+1)
  let f := fun u : ℕ × ℕ ↦ u.1-u.2
  have mem (u : ℕ × ℕ) (h : u ∈ U) : u.1 ∈ I ∧ u.2 ≤ m := by
    unfold U at h
    rw [Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff] at h
    exact h
  have D : U.image f ⊆ Finset.range (n+1) := by
    intro y z
    obtain ⟨u,t,rfl⟩ := Finset.mem_image.mp z
    have e := (a _ (mem _ t).1).2.1
    exact Finset.mem_range.mpr (by unfold f;omega)
  have F : InjOn f U := by
    intro x y z t e
    obtain ⟨u,v⟩ := mem x y
    obtain ⟨w,h⟩ := mem z t
    obtain ⟨k,_,A⟩ := a _ u
    obtain ⟨g,_,B⟩ := a _ w
    unfold f at e
    rcases lt_trichotomy x.1 z.1 with l|l|l
    · have := H.gap A B l
      omega
    · exact Prod.ext l (by omega)
    have := H.gap B A l
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i ↦ ‖dyn c i‖⁻¹) D
    (fun _ _ _ ↦ by positivity))
  rw [Finset.sum_image F]
  unfold U f
  rw [Finset.sum_product]
  exact Finset.sum_le_sum fun _ l ↦ (past_weight s (a _ l).1).le

end
end MandelbrotArea.Periods.Surgery.RootFloor
