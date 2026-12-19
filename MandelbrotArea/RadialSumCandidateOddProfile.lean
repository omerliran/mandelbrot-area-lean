module

public import MandelbrotArea.RadialSumCandidateOddDyadic
public import MandelbrotArea.RadialSumCandidateCubicTests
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
# A periodwise test of the contact-order candidates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine

open scoped Classical

/-- The individual term assigned by the order filter to period `q`.
No assumption that the true area profile agrees with this rule. -/
@[expose] public def profile (d m q : ℕ) :=
  if 1 < q ∧ ¬d ∣ q then
    -(π/m)*((q.totient:ℝ)/(q:ℝ)^4) else 0

private def selectAll (d : ℕ) (w : ℂ) :=
  if 1 < orderOf w ∧ ¬d ∣ orderOf w then 1/(orderOf w:ℝ)^4 else 0

private lemma fiber (d m q : ℕ) :
    (∑' w : (orderOf (G:=ℂ) ⁻¹' {q}), -(π/m)*selectAll d w) = profile d m q := by
  let S := orderOf (G:=ℂ) ⁻¹' {q}
  have e (w : S) : selectAll d w =
      (if 1 < q ∧ ¬d ∣ q then 1/(q:ℝ)^4 else 0) := by
    rw [selectAll,show orderOf w.val=q from w.property]
  simp_rw [e]
  unfold profile
  split
  next h =>
    have a := zero_lt_one.trans h.1
    have v : S = ↑(primitiveRoots q ℂ) := by
      ext z
      exact ((mem_primitiveRoots a).trans IsPrimitiveRoot.iff_orderOf).symm
    change (∑' _ : S, -(π/m)*(1/(q:ℝ)^4)) = _
    rw [v,tsum_fintype,Finset.sum_const,Finset.card_univ]
    simp [(primitive a).card_primitiveRoots]
    ring
  · simp

public theorem profile_total (hd : 1 < d) (m : ℕ) :
    HasSum (profile d m) (-(π/m)*excluded d) := by
  have v : ∀ w ∉ range (@Subtype.val ℂ Turn), selectAll d w = 0 := by
    intro w e
    exact ite_eq_right (fun t ↦ e ⟨⟨w,t.1⟩,rfl⟩)
  have r : HasSum (selectAll d) (excluded d) := by
    refine (Subtype.val_injective.hasSum_iff v).mp ((excluded_total hd).congr_fun ?_)
    intro w
    by_cases e : d ∣ orderOf w.val <;>
      simp [Function.comp_apply,selectAll,turn,show 1 < orderOf w.val from w.property,e,Affine.weight]
  have h := (r.mul_left (-(π/m))).tsum_fiberwise orderOf
  simp_rw [fiber] at h
  exact h

public theorem no_profile (d m : ℕ) :
    Affine.balance 3 ≠ profile d m 3 := by
  have a := Cubic.defect.1
  have b := Cubic.defect.2
  have c : Nat.totient 3 = 2 := by decide
  unfold profile
  split
  · rw [c]
    push_cast
    by_cases e : m=0
    · rw [e]
      norm_num
      linarith
    have t : (m:ℝ) ≠ 0 := by exact_mod_cast e
    intro f
    field_simp at f
    have u : 0 < -Affine.balance 3 := by linarith
    rcases le_or_gt m 47 with k|k
    · have z : (m:ℝ) ≤ 47 := by exact_mod_cast k
      linarith [mul_le_mul_of_nonneg_right z u.le,Real.pi_gt_d20]
    · have z : (48:ℝ) ≤ m := by exact_mod_cast k
      linarith [mul_le_mul_of_nonneg_right z u.le,Real.pi_lt_d20]
  · linarith

@[expose] public def discrepancy (q : ℕ) := Affine.balance q - profile 2 105 q

public theorem criterion_profile :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial ↔
      HasSum discrepancy 0 := by
  have p := profile_total (by decide : 1 < 2) 105
  rw [excluded_two] at p
  push_cast at p
  have a : HasSum discrepancy ((∑' U,Affine.correction U)-oddTarget) :=
    Affine.balance_total.sub p
  rw [criterion,Affine.correction_total.summable.hasSum_iff,
    a.summable.hasSum_iff,a.tsum_eq,sub_eq_zero]

public theorem discrepancy_three :
    -0.000896459900915072925 < discrepancy 3 ∧
      discrepancy 3 < -0.000896459900915072917 := by
  rw [discrepancy,profile,ite_eq_left (by decide),show Nat.totient 3 = 2 by decide]
  push_cast
  constructor <;> linarith [Cubic.defect.1,Cubic.defect.2,Real.pi_gt_d20,Real.pi_lt_d20]

public theorem tail_iff :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial ↔
      HasSum (fun n ↦ discrepancy (n+4)) (-discrepancy 3) := by
  rw [criterion_profile,← hasSum_nat_add_iff' 4]
  have a : discrepancy 0 = 0 := by
    rw [discrepancy,Affine.balance_zero,profile,ite_eq_right (by decide),sub_zero]
  have b : discrepancy 1 = 0 := by
    rw [discrepancy,Affine.balance_one,profile,ite_eq_right (by decide),sub_zero]
  have c : discrepancy 2 = 0 := by
    rw [discrepancy,show Affine.balance 2 = 0 from Affine.two_correction,profile,
      ite_eq_right (by decide),sub_zero]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_one,a,b,c,zero_add,zero_add,zero_add,zero_sub]

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
