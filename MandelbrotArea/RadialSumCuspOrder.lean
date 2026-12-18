module

public import MandelbrotArea.RadialSumCuspMode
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
# The order of critical angular modes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma F_bound (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖ = 1) :
    ‖F q 1 x z‖ ≤ 1 := by
  have y := F_series t h one_pos e
  rw [←y.tsum_eq,←(prob_sum t one_pos).tsum_eq]
  refine (norm_tsum_le_tsum_norm y.summable.norm).trans
    (y.summable.norm.tsum_le_tsum (fun m ↦ ?_) (prob_sum t one_pos).summable)
  rw [norm_mul,norm_pow,e,one_pow,mul_one,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg h.1.le,Real.norm_of_nonneg (prob_nonneg t.pos _ _)]
  exact mul_le_of_le_one_right (prob_nonneg t.pos _ _) (pow_le_one₀ h.1.le h.2.le)

public lemma D_eq (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖ = 1) (u : 0 < j) :
    D q j x z = ((1+(root (4*arg q x z))⁻¹)/2) * F q j x z := by
  let a := arg q x z
  have b : ‖4*a‖ < 1 := by
    rw [norm_mul,Complex.norm_ofNat]
    linarith [show ‖a‖ < 1/4 from arg_norm t h e]
  have o : 4*a ≠ 1 := by intro i;rw [i,norm_one] at b;exact b.false
  have r := W_deriv b.le o
  have s : HasDerivAt (fun z : ℂ ↦ 4*z) 4 a := by
    simpa using (hasDerivAt_id' a).const_mul 4
  have k := ((r.comp _ (h:=fun z : ℂ ↦ 4*z) s).fun_pow j).deriv
  change deriv (low j) a = _ at k
  rw [comp_apply] at k
  have cr := root_ne o
  have ca := Complex.ofReal_ne_zero.mpr (a_pos t.pos).ne'
  change a * deriv (low j) a / (amp q:ℂ)^j / j =
    ((1+(root (4*a))⁻¹)/2) * (W (4*a)^j/(amp q:ℂ)^j)
  rw [k]
  have i : W (4*a)^j = W (4*a)^(j-1)*W (4*a) := by
    rw [←pow_succ, Nat.sub_add_cancel u]
  rw [i]
  have v := Endpoint.branch (4*a)
  rw [J] at v
  have cj : (j:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  generalize W (4*a) = w at *
  generalize root (4*a) = r at *
  field_simp
  linear_combination -w^(j-1)*v

@[expose] public def integrand (q : ℕ) (x : ℝ) (j : ℕ) (z : ℂ) :=
  D q j x z * conj (F q j x z)

public lemma integrand_re (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖ = 1) (u : 0 < j) :
    (integrand q x j z).re = ((1+(root (4*arg q x z))⁻¹)/2).re *
      (‖F q 1 x z‖^2)^j := by
  have i : F q j x z = F q 1 x z ^ j := by simp [F,low, div_pow]
  rw [integrand,D_eq t h e u,mul_assoc,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero, Complex.normSq_eq_norm_sq,i,norm_pow,pow_right_comm]

public lemma int_cont (t : q.Prime) (h : x ∈ Ioo 0 1) (j : ℕ) :
    ContinuousOn (integrand q x j) (Metric.sphere 0 1) := by
  intro z e
  have u := low_analytic (arg_norm t h (show ‖z‖ = 1 by simpa using e)) j
  have a : ContinuousAt (arg q x) z := by unfold arg;fun_prop
  have g := u.continuousAt.comp a
  have r := u.deriv.continuousAt.comp a
  apply ContinuousAt.continuousWithinAt
  exact (((a.mul r).div_const _).div_const _).mul (g.div_const _).star

public theorem mode_anti (t : q.Prime) (h : x ∈ Ioo 0 1) (u : 0 < i) (v : i ≤ j) :
    mode q x j ≤ mode q x i := by
  have w (k : ℕ) (u : 0 < k) : mode q x k =
      circleAverage (Complex.reCLM ∘ integrand q x k) 0 1 := by
    rw [Complex.reCLM.circleAverage_comp_comm
      (ContinuousOn.circleIntegrable zero_le_one (int_cont t h k))]
    unfold integrand
    rw [←parseval t h u]
    rfl
  rw [w j (u.trans_le v),w i u]
  have d (k : ℕ) := ContinuousOn.circleIntegrable zero_le_one
    (Complex.reCLM.continuous.comp_continuousOn (int_cont t h k))
  refine Real.circleAverage_mono (d j) (d i) fun z e ↦ ?_
  have a : ‖z‖ = 1 := by simpa using e
  change (integrand q x j z).re ≤ (integrand q x i z).re
  rw [integrand_re t h a (u.trans_le v),integrand_re t h a u]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (F_bound t h a)) v) ?_
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.one_re,Complex.inv_re]
  exact div_nonneg (add_nonneg zero_le_one (div_nonneg (root_re _) (Complex.normSq_nonneg _)))
    (by norm_num)

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
