module

public import MandelbrotArea.RadialSumCandidateOrbitStep
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A lower bound for any finite family of distinct certified centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Orbit

variable {C : ℂ} {m : ℝ}

private lemma conjugates (z : ℂ) (n : ℕ) :
    critical n (conj z) = conj (critical n z) ∧
    dyn (conj z) n = conj (dyn z n) ∧
    deriv (critical n) (conj z) = conj (deriv (critical n) z) := by
  induction n with
  | zero => simp [critical,dyn,orbit]
  | succ n h =>
    rw [dyn_succ,dyn_succ,param_succ,param_succ]
    simp [critical,h,map_ofNat]

public theorem Certified.conjugate (h : Certified C r n m) :
    Certified (conj C) r n m := by
  obtain ⟨z,t,v,g,u⟩ := h
  refine ⟨conj z,?_,?_,?_,?_⟩
  · simpa [dist_eq_norm,← map_sub] using t
  · simp [(conjugates z n).1,v]
  · intro i hi
    simp [(conjugates z i).1,g i hi]
  · rw [centerDerivative,(conjugates z n).2.1,(conjugates z n).2.2]
    have e : 2 * conj (dyn z n) * conj (deriv (critical n) z) =
        conj (centerDerivative z n) := by simp [centerDerivative,map_ofNat]
    rwa [e,Complex.norm_conj]

public theorem Certified.component (h : Certified C r n m) :
    ∃ U ∈ Collar.block (n+1), dist (central U).val C ≤ r ∧
      π ≤ m^2 * volume.real U.val := by
  obtain ⟨z,t,v,g,u⟩ := h
  let a : ↑centers := ⟨z,n,v⟩
  have k : index a = n := by
    obtain ⟨s,d⟩ := index_spec a
    rcases lt_trichotomy (index a) n with l|l|l
    · exact (g _ l s).elim
    · exact l
    · exact (d _ l v).elim
  have e : central (componentOf a) = a := center_bijection.1 (central_spec _)
  have q : jac (componentOf a) ≤ m := by
    rw [jac,e,← index,k]
    exact u
  have i : period (componentOf a) = n+1 := by
    unfold index at k
    have l := period_pos (componentOf a)
    omega
  refine ⟨componentOf a,Collar.mem_block.mpr i,e.symm ▸ t,
    (center_estimate (componentOf a)).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) q _) measureReal_nonneg

public theorem lower {k : ℕ} (C : Fin k → ℂ) (M : Fin k → ℝ)
    (h : ∀ i, Certified (C i) r n (M i))
    (q : ∀ i, 0 < M i) (s : ∀ i j, i ≠ j → 2*r < dist (C i) (C j)) :
    (∑ i, 1/(M i)^2)*π ≤ Periods.area (n+1) := by
  classical
  choose U e t u using fun i ↦ (h i).component
  have a : Injective U := by
    intro i j l
    by_contra k
    have d := dist_triangle (C i) (central (U i)).val (C j)
    have b := t i
    rw [dist_comm,l] at b
    rw [l] at d
    linarith [s i j k,t j]
  rw [Finset.sum_mul,Collar.area_block]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (s:=Finset.univ.image U) ?_ (fun _ _ _ ↦ measureReal_nonneg))
  · rw [Finset.sum_image a.injOn]
    apply Finset.sum_le_sum
    intro i _
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀' (pow_pos (q i) _)).mpr (u i)
  · intro V v
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp v
    exact e i

end Candidate.Orbit

end
end MandelbrotArea.Periods.RadialSum
