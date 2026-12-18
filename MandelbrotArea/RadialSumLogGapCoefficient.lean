module

public import MandelbrotArea.RadialSumLogGapCycles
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
# Cauchy residues against any Laurent monomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Gap

open Polynomial

variable {a : ↑centers}

@[expose] public def poleJet (n : ℕ) (a : ↑centers) (j : ℕ) (c : ℂ) :=
  kernel n a (fun z ↦ (pole 0 z)^j * pole c z)

public lemma jet_analytic (u : a ∈ Susceptibility.roots n) (b : 0 ≠ a.val) (j : ℕ) :
    AnalyticAt ℂ (poleJet n a j) 0 := by
  let f := fun z ↦ (pole 0 z)^j
  have h : AnalyticAt ℂ f a.val := (pole_analytic b).fun_pow j
  let A := fun w ↦ numerator (n+1) a.val w * f (a.val+w)
  have d : AnalyticAt ℂ A 0 := (numerator_analytic _ _).fun_mul
    (h.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero _))
  have z := polar_analytic (n+1) A (sub_ne_zero.mpr b)
  apply (z.comp_of_eq (show AnalyticAt ℂ (fun t : ℂ ↦ t-a.val) 0 from
    analyticAt_id.fun_sub analyticAt_const) rfl).congr
  filter_upwards [eventually_ne_nhds b] with w v
  rw [comp_apply,polar_coeff d (sub_ne_zero.mpr v),poleJet,← test_equality u
    (h.fun_mul (pole_analytic v)),tested]
  simp only [A,f,pole,sub_add_eq_sub_sub,mul_assoc]

public lemma jet_next (u : a ∈ Susceptibility.roots n) (b : 0 ≠ a.val) (j : ℕ) :
    poleJet n a j =ᶠ[𝓝 0] fun c ↦ poleJet n a j 0 + c*((-1)*poleJet n a (j+1) c) := by
  filter_upwards [eventually_ne_nhds b] with c e
  have d := pole_difference u ((pole_analytic b).fun_pow j) b e
  simp only [poleJet,pow_succ,d,← mul_assoc c (-1),mul_neg,mul_one]

public theorem jet_coeff (u : a ∈ Susceptibility.roots n) (b : 0 ≠ a.val) (j q : ℕ) :
    coeff (poleJet n a j) q = (-1:ℂ)^q * poleJet n a (j+q) 0 := by
  induction q generalizing j with
  | zero => simp [Reversion.zero]
  | succ q ih =>
    have h := jet_analytic u b (j+1)
    have l := (analyticAt_const (v:=(-1:ℂ))).fun_mul h
    have r : AnalyticAt ℂ (fun z ↦ z * (-1*poleJet n a (j+1) z)) 0 :=
      analyticAt_id.fun_mul l
    rw [coeff_congr (jet_next u b j),coeff_add analyticAt_const r,const_coeff,
      zero_add,Reversion.shift l,Reversion.scale h,ih,pow_succ',
      show j+(q+1) = j+1+q by omega,mul_assoc]

public theorem coefficient_law (u : a ∈ Susceptibility.roots n) (b : 0 ≠ a.val) (q : ℕ) :
    coeff (poleJet n a 0) q = (-1:ℂ)^q * kernel n a (fun z ↦ (pole 0 z)^(q+1)) := by
  rw [jet_coeff u b,Nat.zero_add,poleJet]
  simp only [pow_succ]

public lemma admissible_index (t : p ∈ (n+1).divisors.erase 1) (l : a ∈ exactCenters p) :
    a ∈ Susceptibility.roots n ∧ 0 ≠ a.val := by
  obtain ⟨h,u⟩ := Finset.mem_erase.mp t
  have d := divisor_pos u
  exact ⟨root_iff.mpr (show duration a.val ∣ n+1 by
    rw [exactCenter_iff.mp l]; exact Nat.dvd_of_mem_divisors u),
    (center_ne (by omega : 1 < p) l).symm⟩

@[expose] public def combined (n : ℕ) (c : ℂ) :=
  ∑ p ∈ (n+1).divisors.erase 1, ∑ a ∈ exactCenters p, poleJet n a 0 c

public lemma parts_analytic (t : p ∈ (n+1).divisors.erase 1) :
    AnalyticAt ℂ (fun c ↦ ∑ a ∈ exactCenters p, poleJet n a 0 c) 0 :=
  Finset.analyticAt_fun_sum _ fun _ l ↦ jet_analytic (admissible_index t l).1
    (admissible_index t l).2 0

public lemma combined_analytic (n : ℕ) : AnalyticAt ℂ (combined n) 0 :=
  Finset.analyticAt_fun_sum _ fun _ ↦ parts_analytic

public theorem combined_coeff (n q : ℕ) :
    coeff (combined n) q = (-1:ℂ)^q *
      ∑ p ∈ (n+1).divisors.erase 1, ∑ a ∈ exactCenters p,
        kernel n a (fun z ↦ (pole 0 z)^(q+1)) := by
  unfold combined
  rw [coeff_fin _ (fun _ h ↦ parts_analytic h),Finset.mul_sum]
  refine Finset.sum_congr rfl fun p h ↦ ?_
  rw [coeff_fin _ (fun a l ↦ jet_analytic (admissible_index h l).1
    (admissible_index h l).2 0),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ l ↦ coefficient_law (admissible_index h l).1
    (admissible_index h l).2 q

namespace Motion

variable (M : Motion (n+1))

public lemma together : M.repelling =ᶠ[𝓝 0] fun c ↦ M.reciprocal 1 c + combined n c := by
  have a := (M.reciprocal_analytic 1 (one_phase _ M.pos)).fun_add (combined_analytic n)
  apply (M.repelling_analytic.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    a.continuousAt).mp
  filter_upwards [M.decomposition,eventually_allowed M.pos] with c e h
  rw [add_comm (M.reciprocal 1 c),← sub_eq_iff_eq_add,e,combined]
  refine Finset.sum_congr rfl fun p u ↦ ?_
  have t := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp u).2
  have y : allowed p c := fun j d ↦ h j (d.trans t)
  rw [regular_kernel y t]
  simp only [poleJet,pow_zero,one_mul,pole]

public theorem positive_coeff (u : 0 < q) (b : q < n+1) :
    coeff (combined n) q = -coeff (M.reciprocal 1) q := by
  have e := M.trace_gap u b
  rw [coeff_congr M.together,
    coeff_add (M.reciprocal_analytic 1 (one_phase _ M.pos)) (combined_analytic n)] at e
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)

end Motion

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
