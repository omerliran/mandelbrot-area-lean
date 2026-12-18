module

public import MandelbrotArea.RadialSumChartEnergy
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
# The source is a nonlinear defect with an exact zero at the root
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

open scoped Classical

@[expose] public def emission (i : ℕ) (e : Edge) :=
  if e.1 = first then
    if i = 0 then deriv (extended (target e)) 1 else 0
  else gain e.2 i * modes e.1 i

@[expose] public def expected (U : ↑components) (i : ℕ) :=
  Function.extend target (emission i) (fun _ ↦ 0) U

public lemma expected_edge (e : Edge) (i : ℕ) : expected (target e) i = emission i e :=
  distinct.extend_apply _ _ _

public lemma expected_zero (h : U ∉ range target) (i : ℕ) : expected U i = 0 :=
  Function.extend_apply' _ _ _ h

public lemma emission_sum (e : Edge) :
    HasSum (fun i ↦ emission i e) (deriv (extended (target e)) 1) := by
  rcases e with ⟨U,w⟩
  by_cases h : U = first
  · simpa [emission,h] using hasSum_ite_eq (0:ℕ) (deriv (extended (target (U,w))) 1)
  obtain ⟨_,b⟩ := contact U w
  have j : (orderOf w.val : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans w.property).ne'
  have d : deriv (extended (target (U,w))) 1 =
      (-w.val/(orderOf w.val:ℂ)^2)*deriv (extended U) w.val := by
    rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ j)]
    exact b.scale
  rw [d]
  refine ((modes_expand U (unit_norm w)).mul_left _).congr_fun ?_
  intro i
  simp only [emission,ite_eq_right h,gain,pow_succ]
  ring

public lemma expected_sum (U : ↑components) :
    HasSum (expected U) (deriv (extended U) 1) := by
  by_cases e : U ∈ range target
  · obtain ⟨u,rfl⟩ := e
    exact (emission_sum u).congr_fun (expected_edge u)
  have y := not_ne_iff.mp (mt in_range.mpr e)
  rw [y]
  exact hasSum_zero.congr_fun (expected_zero e)

@[expose] public def source (U : ↑components) (i : ℕ) :=
  if U = first then 0 else modes U i - expected U i

public theorem source_sum (U : ↑components) : HasSum (source U) 0 := by
  unfold source
  by_cases h : U = first
  · simp [h]
  have b : HasSum (modes U) (deriv (extended U) 1) := by simpa using modes_expand U norm_one
  simpa [h] using b.sub (expected_sum U)

public theorem source_first (U : ↑components) :
    source U 0 = -∑' i, source U (i+1) := by
  have e := (hasSum_nat_add_iff' 1).mpr (source_sum U)
  rw [Finset.sum_range_one,zero_sub] at e
  rw [e.tsum_eq,neg_neg]

@[expose] public def errors := signal charts - seed

public lemma start_on_edge (U : ↑components) (w : Turn) (i : ℕ) :
    starts (target (U,w),i) =
      if U = first then if i = 0 then tangent w else 0 else 0 := by
  by_cases h : U = first ∧ i = 0
  · obtain ⟨rfl,rfl⟩ := h
    change starts (direct w) = _
    rw [starts,direct_injective.extend_apply,ite_eq_left rfl,ite_eq_left rfl]
  have y : (target (U,w),i) ∉ range direct := by
    rintro ⟨z,e⟩
    have b : (first,z) = (U,w) := distinct (congrArg Prod.fst e)
    have p : 0 = i := congrArg Prod.snd e
    exact h ⟨(congrArg Prod.fst b).symm,p.symm⟩
  rw [starts,Function.extend_apply' _ _ _ y]
  split
  next t => rw [ite_eq_right (fun e ↦ h ⟨t,e⟩)]
  rfl

public theorem errors_eq (U : ↑components) (i : ℕ) :
    errors (U,i) = scale i * source U i := by
  change data (U,i) - spread data (U,i) - starts (U,i) = _
  by_cases e : U ∈ range target
  · obtain ⟨⟨V,w⟩,rfl⟩ := e
    have b : target (V,w) ≠ first := fun t ↦ first_not_target ⟨_,t⟩
    have y := spread_edge data ((V,i),w)
    rw [start_on_edge]
    change spread data (target (V,w),i) = gain w i * data (V,i) at y
    rw [y,source,ite_eq_right b,expected_edge]
    by_cases h : V = first
    · subst V
      by_cases g : i = 0
      · subst i
        simp [data,b,emission,tangent,mul_sub]
      · simp [data,b,emission,g]
    · simp [data,b,h,emission]
      ring
  have y : (U,i) ∉ range child := by
    rintro ⟨⟨⟨V,j⟩,w⟩,l⟩
    exact e ⟨(V,w),congrArg Prod.fst l⟩
  have v : (U,i) ∉ range direct := by
    rintro ⟨w,l⟩
    exact y ⟨_,l⟩
  rw [spread_zero _ _ y,starts,Function.extend_apply' _ _ _ v,source,expected_zero e]
  by_cases h : U = first <;> simp [data,h]

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
