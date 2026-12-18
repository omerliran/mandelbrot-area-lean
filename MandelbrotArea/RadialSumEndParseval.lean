module

public import MandelbrotArea.RadialSumEndSeries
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
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# A Parseval identity for the balanced hypergeometric series
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Endpoint

open Susceptibility Rotation
open Real (circleAverage)
open Complex (I)
variable {u v : ℂ} {r s : ℕ}

@[expose] public def term (q : ℕ) (x : ℝ) (r : ℕ) : ℝ :=
  (q:ℝ)/↑(q+r) * Band.A q r * Band.D q r * (x^2/16)^(q+r)

public lemma product (t : 0 < q) (h : 0 < x) (r : ℕ) :
    left q x (r+(q+q)) * conj (right q x (r+(q+q))) = (term q x r:ℂ) := by
  have a : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  have b : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  rw [left, right,show r+(q+q) = q+r+q by omega,
    ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,
    ite_eq_right (by omega : q ≠ q+r+q),sub_zero,low_band t,high_band t,
    pow_add _ (q+r) q,term]
  simp only [map_mul,map_div₀,map_neg,map_natCast,map_pow,map_ofNat,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  rw [show (x:ℂ)^2/16 = (x/4:ℂ)*(x/4) by ring,mul_pow ((x:ℂ)/4) (x/4) (q+r),
    div_pow ((x:ℂ)) 4 q, show (4:ℂ)^q=2^q*2^q by rw [←mul_pow];norm_num]
  field_simp

@[expose] public def G (q : ℕ) (z : ℂ) :=
  -(z/(2*root z)) * W z^(q-1) * conj ((W z)⁻¹^q-1)

public lemma phase (e : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,e,one_pow,Complex.ofReal_one]

public lemma corrected (h : 0 < x) (e : ‖z‖ = 1) (q : ℕ) :
    conj ((W (x*z))⁻¹^q - 1) =
      z^q / (x:ℂ)^q * conj (second q x z) := by
  have a := Complex.ofReal_ne_zero.mpr h.ne'
  have b : z ≠ 0 := norm_ne_zero_iff.mp (by rw [e];exact one_ne_zero)
  have d := W_ne (mul_ne_zero a b)
  rw [second,high,show (4:ℂ)*((x/4)*z)=x*z by ring]
  have y : (W (x*z))⁻¹^q - 1 =
      (J (x*z)^q - ((x:ℂ)*z)^q)/((x:ℂ)*z)^q := by
    have u : (W (x*z))⁻¹ = J (x*z) / (x*z) := by
      field_simp
      linear_combination -(branch (x*z))
    rw [u,div_pow,sub_div,div_self (pow_ne_zero _ (mul_ne_zero a b))]
  rw [y,map_div₀,map_pow,mul_comm _ (conj _),map_mul,Complex.conj_ofReal]
  have c : conj z = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm,phase e])
  rw [c,mul_pow _ (z⁻¹),inv_pow]
  field_simp

public lemma pairing (t : 0 < q) (h : 0 < x) (b : x < 1) (e : ‖z‖ = 1) :
    first q x z * conj (second q x z) = G q (x*z) := by
  have i : ‖(x:ℂ)*z‖ < 1 := by
    rw [norm_mul,e,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact b
  have r := W_deriv i.le (by intro g;rw [g,norm_one] at i;exact i.false)
  have s : HasDerivAt (fun u : ℂ ↦ 4*u) 4 ((x/4:ℂ)*z) := by
    simpa using (hasDerivAt_id' ((x/4:ℂ)*z)).const_mul 4
  have w : W (4*((x/4:ℂ)*z)) = W (x*z) := by congr 1;ring
  have u : HasDerivAt W ((2*root (x*z))⁻¹) (4*((x/4:ℂ)*z)) := by
    rwa [show (4:ℂ)*((x/4)*z)=x*z by ring]
  have j := ((u.comp _ s).fun_pow q).deriv
  change deriv (low q) _ = _ at j
  rw [comp_apply,w] at j
  have a : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  rw [first,j,G,corrected h e]
  field_simp

@[expose] public def average (q : ℕ) (x : ℝ) :=
  circleAverage (fun z ↦ G q (x*z)) 0 1

public theorem series (t : 0 < q) (h : 0 < x) (b : x < 1) :
    HasSum (fun r ↦ (term q x r:ℂ)) (average q x) := by
  have y := (hasSum_nat_add_iff' (q+q)).mpr (cross
    (f:=first q x) (g:=second q x) (A:=left q x) (B:=right q x)
    (fun z e ↦ first_series q h b e) (fun z e ↦ second_series q h b e))
  rw [Finset.sum_eq_zero (fun k l ↦ by rw [left_quiet (Finset.mem_range.mp l),zero_mul]),
    sub_zero, Real.circleAverage_congr_sphere (f₂:=fun z ↦ G q (x*z)) (fun z e ↦
      pairing t h b (by rw [abs_one] at e;exact mem_sphere_zero_iff_norm.mp e))] at y
  exact y.congr_fun fun r ↦ (product t h r).symm

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
