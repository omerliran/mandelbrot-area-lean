module

public import MandelbrotArea.RadialSumPairCycleCount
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
# Exact-period residues tested against powers of the parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

@[expose] public def row (n p m : ℕ) :=
  ∑ a ∈ exactCenters p, tested n a.val (· ^ m)

@[expose] public def mixed (n p m : ℕ) (c : ℂ) :=
  ∑ a ∈ exactCenters p, tested n a.val (fun z ↦ z^m * (c-z)⁻¹)

public theorem single_limit (n m : ℕ) (a : ℂ) :
    Tendsto (fun c ↦ c * tested n a (fun z ↦ z^m * (c-z)⁻¹))
      (cobounded ℂ) (𝓝 (tested n a (· ^ m))) := by
  have h : AnalyticAt ℂ (fun z ↦ numerator (n+1) a z * (a+z)^m) 0 :=
    (numerator_analytic _ _).fun_mul ((analyticAt_const.fun_add analyticAt_id).fun_pow m)
  refine (residue_limit h n a).congr' ?_
  filter_upwards [Susceptibility.far a] with c d
  rw [polar_coeff h (sub_ne_zero.mpr d),tested]
  simp only [mul_assoc,sub_add_eq_sub_sub]

public theorem mixed_limit (n p m : ℕ) :
    Tendsto (fun c ↦ c * mixed n p m c) (cobounded ℂ) (𝓝 (row n p m)) := by
  simp only [row,mixed,Finset.mul_sum]
  exact tendsto_finsetSum _ (fun a _ ↦ single_limit _ _ _)

public theorem single_next (n m : ℕ) (d : c ≠ a) :
    c * tested n a (fun z ↦ z^m * (c-z)⁻¹) =
    tested n a (· ^ m) + tested n a (fun z ↦ z^(m+1) * (c-z)⁻¹) := by
  have h : AnalyticAt ℂ (fun z ↦ a+z) 0 := analyticAt_const.fun_add analyticAt_id
  have u : AnalyticAt ℂ (fun z ↦ (c-(a+z))⁻¹) 0 :=
    (analyticAt_const.fun_sub h).fun_inv (by simpa using sub_ne_zero.mpr d)
  have t := numerator_analytic (n+1) a
  rw [tested,tested,tested,← Reversion.scale (t.fun_mul ((h.fun_pow m).fun_mul u)),
    ← coeff_add (t.fun_mul (h.fun_pow m)) (t.fun_mul ((h.fun_pow (m+1)).fun_mul u))]
  apply coeff_congr
  filter_upwards [((analyticAt_const (v:=c)).fun_sub h).continuousAt.eventually_ne
      (y:=0) (by simpa using sub_ne_zero.mpr d)] with z b
  rw [pow_succ]
  field_simp
  ring

public theorem mixed_next (n p m : ℕ) :
    ∀ᶠ c in cobounded ℂ, c * mixed n p m c = row n p m + mixed n p (m+1) c := by
  filter_upwards [(eventually_all_finset (exactCenters p)).mpr
    (fun a _ ↦ Susceptibility.far a.val)] with c b
  rw [mixed,mixed,row,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a t ↦ single_next _ _ (b a t)

public theorem mixed_zero (t : 0 < p) (u : 0 < k) :
    ∀ᶠ c in cobounded ℂ, exactPower p k c = mixed (p*k-1) p 0 c := by
  have y := Nat.mul_pos t u
  have d : p ∣ p*k-1+1 := by rw [Nat.sub_add_cancel y]; exact dvd_mul_right _ _
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 6),
    (eventually_all_finset (exactCenters p)).mpr
      (fun a _ ↦ Susceptibility.far a.val)] with c b v
  have h := exact_kernel (large_repels b) d
  rw [Nat.sub_add_cancel y,Nat.mul_div_cancel_left _ t] at h
  rw [h,mixed]
  refine Finset.sum_congr rfl fun a t ↦ ?_
  have r : a ∈ Susceptibility.roots (p*k-1) := root_iff.mpr (by rwa [exactCenter_iff.mp t])
  have w : AnalyticAt ℂ (fun z ↦ (c-z)⁻¹) a.val :=
    (analyticAt_const.fun_sub analyticAt_id).fun_inv (sub_ne_zero.mpr (v a t))
  simp only [pow_zero,one_mul,tested_root a r w,kernel]

public theorem threshold (t : 0 < p) (u : 0 < k) (d : 2*m < p*k) :
    ∀ᶠ c in cobounded ℂ, c^m * exactPower p k c = mixed (p*k-1) p m c := by
  induction m with
  | zero => simpa only [pow_zero,one_mul] using mixed_zero t u
  | succ m ih =>
    have h := ih (by omega)
    have v : Tendsto (fun c ↦ c^(m+1)*exactPower p k c) (cobounded ℂ) (𝓝 0) := by
      simpa only [mul_zero] using exact_limit t (decay t d)
    have b : row (p*k-1) p m = 0 := by
      refine tendsto_nhds_unique (mixed_limit _ _ _) (v.congr' ?_)
      filter_upwards [h] with c e
      rw [pow_succ',mul_assoc,e]
    filter_upwards [h,mixed_next (p*k-1) p m] with c e w
    rw [pow_succ',mul_assoc,e,w,b,zero_add]

public theorem row_limit (t : 0 < p) (u : 0 < k) (d : 2*m < p*k) :
    Tendsto (fun c ↦ c^(m+1)*exactPower p k c) (cobounded ℂ) (𝓝 (row (p*k-1) p m)) := by
  refine (mixed_limit _ _ _).congr' ?_
  filter_upwards [threshold t u d] with c h
  rw [pow_succ',mul_assoc,h]

public theorem row_zero (t : 0 < p) (u : 0 < k) (d : 2*(m+1) < p*k) :
    row (p*k-1) p m = 0 := by
  have v := exact_limit t (decay t d)
  rw [mul_zero] at v
  exact tendsto_nhds_unique (row_limit t u (by omega)) v

public theorem row_even (t : 0 < p) (u : 0 < d) (e : p*d = m+1) :
    row (p*(2*d)-1) p m = 2*(Arithmetic.count p:ℂ) * ((-4:ℂ)^p)⁻¹ ^ d := by
  have h : p*(2*d) = 2*(m+1) := by rw [← e]; ring
  have v := exact_limit t (even t d)
  rw [e] at v
  exact tendsto_nhds_unique (row_limit t (by omega) (by omega)) v

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
