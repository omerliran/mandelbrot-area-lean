module

public import MandelbrotArea.RadialSumCuspRadical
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
# Uniform angular concentration at the cusp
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

@[expose] public def span (q : ℕ) := (1+(1-amp q)⁻¹)/2

public lemma span_pos (t : q.Prime) : 0 < span q := by
  have := sub_pos.mpr (a_lt t)
  unfold span
  positivity

public lemma floor_eq (q : ℕ) : 4*floorRadius q = amp q * (2-amp q) := by
  rw [amp,floorRadius];ring

public lemma angle (e : ‖z‖ = 1) : 0 ≤ 1-z.re :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq e)

public lemma root_lower (q : ℕ) (h : x ∈ Ioo 0 1) (u : 0 < q) :
    (1-amp q)^2 + 4*floorRadius q*x*(1-z.re) ≤ (root (4*arg q x z)).re^2 := by
  have b := congrArg Complex.re (Endpoint.square (4*arg q x z))
  rw [sq,Complex.mul_re,Complex.sub_re,Complex.one_re,
    show 4*arg q x z = (↑(4*floorRadius q*x):ℂ)*z by rw [arg];push_cast;ring,
    Complex.re_ofReal_mul] at b
  rw [show 4*arg q x z = (↑(4*floorRadius q*x):ℂ)*z by rw [arg];push_cast;ring]
  have d := mul_nonneg (floor_pos u).le (sub_nonneg.mpr h.2.le)
  nlinarith [floor_eq q,sq_nonneg
    (root ((↑(4*floorRadius q*x):ℂ)*z)).im]

public lemma slope (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖=1) :
    1-amp q ≤ (root (4*arg q x z)).re := by
  have b := root_lower (z:=z) q h t.pos
  have d := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (floor_pos t.pos).le) h.1.le) (angle e)
  nlinarith [root_re (4*arg q x z)]

public lemma J_floor (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖=1) :
    (2-amp q)^2 + 4*floorRadius q*x*(1-z.re) ≤ ‖J (4*arg q x z)‖^2 := by
  have b := root_lower (z:=z) q h t.pos
  rw [J,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,zero_add]
  nlinarith [slope t h e,sq_nonneg (root (4*arg q x z)).im]

public lemma FJ (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖=1) :
    ‖F q 1 x z‖*‖J (4*arg q x z)‖ = (2-amp q)*x := by
  have p := a_pos t.pos
  rw [F,low,pow_one,pow_one,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
    div_mul_eq_mul_div,←norm_mul,Endpoint.branch,arg,norm_mul,norm_mul,norm_mul,
    Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (floor_pos t.pos).le,
    Real.norm_of_nonneg h.1.le,e,mul_one,←mul_assoc,floor_eq]
  field_simp

public theorem contraction (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖=1) :
    ‖F q 1 x z‖^2 * (1 + floorRadius q*(1-z.re)) ≤ 1 := by
  have p := a_pos t.pos
  have a : 0 < 2-amp q := by linarith [a_lt t]
  have b := J_floor t h e
  have c := mul_nonneg (floor_pos t.pos).le (angle e)
  have d := h.1
  have i : (2-amp q)^2*x^2 ≤ 4*x :=
    mul_le_mul (by nlinarith) (sq_le h.1.le h.2.le) (sq_nonneg _) (by norm_num)
  have l : ((2-amp q)*x)^2 * (1 + floorRadius q*(1-z.re)) ≤ ‖J (4*arg q x z)‖^2 := by
    rw [mul_pow]
    refine le_trans ?_ b
    nlinarith only [mul_le_mul_of_nonneg_right i c,
      mul_le_of_le_one_right (sq_nonneg (2-amp q)) (pow_le_one₀ h.1.le h.2.le (n:=2))]
  have r : 0 < ‖J (4*arg q x z)‖^2 := lt_of_lt_of_le
    (by positivity : 0 < ((2-amp q)*x)^2 * (1 + floorRadius q*(1-z.re))) l
  rw [←FJ t h e,mul_pow,mul_right_comm] at l
  exact (mul_le_mul_iff_left₀ r).mp (by rwa [one_mul])

public lemma slope_bound (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖=1) :
    ((1+(root (4*arg q x z))⁻¹)/2).re ≤ span q := by
  have l := slope t h e
  have a := sub_pos.mpr (a_lt t)
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.one_re,span]
  gcongr
  exact (Complex.re_le_norm _).trans (by
    rw [norm_inv]
    exact inv_anti₀ a (l.trans (Complex.re_le_norm _)))

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
