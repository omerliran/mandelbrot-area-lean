module

public import MandelbrotArea.RadialSumCuspLevy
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
# Normalization at the first sampled product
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

@[expose] public def amp (q : ℕ) := ‖Deform.radius q‖
@[expose] public def level (q : ℕ) := floorRadius q ^ 2

public lemma a_pos (t : 0 < q) : 0 < amp q := norm_pos_iff.mpr (radius_inside t).1
public lemma a_lt (t : q.Prime) : amp q < 1 := Inner.radius_strict t
public lemma level_pos (t : 0 < q) : 0 < level q := pow_pos (floor_pos t) _
public lemma level_small (t : q.Prime) : 16*level q < 1 := by
  rw [level]
  nlinarith only [floor_lt t,floor_pos t.pos]

public lemma root_floor (t : q.Prime) :
    root (4*(floorRadius q:ℂ)) = 1-(amp q:ℂ) := by
  have h : root (4*(floorRadius q:ℂ)) + (1-(amp q:ℂ)) ≠ 0 := by
    intro e
    have b := congrArg Complex.re e
    rw [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at b
    linarith [a_lt t,root_re (4*(floorRadius q:ℂ))]
  have y : 1-4*(floorRadius q:ℂ) = (1-(amp q:ℂ))^2 := by
    rw [floorRadius,amp]
    push_cast
    ring
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ h
  rw [zero_mul,mul_comm,←sq_sub_sq,Endpoint.square,y,sub_self]

public lemma W_floor (t : q.Prime) : W (4*(floorRadius q:ℂ)) = (amp q:ℂ) := by
  rw [W,root_floor t,sub_sub_cancel]

@[expose] public def binom (j m : ℕ) :=
  if j ≤ m then Band.main j (m-j) else 0

@[expose] public def coin (q j m : ℕ) := binom j m * floorRadius q^m / (amp q)^j
@[expose] public def prob (q j m : ℕ) := (j:ℝ)/m * coin q j m
@[expose] public def energy (q j m : ℕ) := (j:ℝ)/m * coin q j m ^ 2

public lemma binom_nonneg (j m : ℕ) : 0 ≤ binom j m := by
  rw [binom]
  split
  · exact (Compare.positive_main _ _).le
  exact le_rfl

public lemma coin_nonneg (t : 0 < q) (j m : ℕ) : 0 ≤ coin q j m :=
  div_nonneg (mul_nonneg (binom_nonneg _ _) (pow_nonneg (floor_pos t).le _))
    (pow_nonneg (a_pos t).le _)

public lemma prob_nonneg (t : 0 < q) (j m : ℕ) : 0 ≤ prob q j m :=
  mul_nonneg (by positivity) (coin_nonneg t _ _)

public lemma energy_nonneg (q j m : ℕ) : 0 ≤ energy q j m := by unfold energy;positivity

public lemma prob_eq (q m : ℕ) (e : 0 < j) :
    (prob q j m:ℂ) = coeff (low j) m * (floorRadius q:ℂ)^m / (amp q:ℂ)^j := by
  rcases Nat.eq_zero_or_pos m with rfl|h
  · simp [prob,coeff,low,W_zero,e.ne']
  have y : (m:ℂ)*coeff (low j) m = (j:ℂ)*binom j m := by
    rw [binom]
    split
    next l =>
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [low_band e,Nat.add_sub_cancel_left,Band.main]
      push_cast;ring
    next l => rw [low_quiet (Nat.lt_of_not_ge l),Complex.ofReal_zero,mul_zero]
  have u : (m:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [prob,coin,(eq_div_iff u).mpr (show coeff (low j) m * m = (j:ℂ)*binom j m by rw [mul_comm];exact y)]
  push_cast
  ring

public lemma f_norm (t : q.Prime) : ‖(floorRadius q:ℂ)‖ < 1/4 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (floor_pos t.pos).le]
  exact floor_lt t

public theorem prob_sum (t : q.Prime) (e : 0 < j) : HasSum (prob q j) 1 := by
  have y := (eval_series (f:=low j) (fun z h ↦ low_analytic h j)
    (f_norm t)).div_const ((amp q:ℂ)^j)
  have a := Complex.ofReal_ne_zero.mpr (a_pos t.pos).ne'
  rw [low,W_floor t,div_self (pow_ne_zero _ a)] at y
  apply Complex.hasSum_ofReal.mp
  rw [Complex.ofReal_one]
  exact y.congr_fun fun m ↦ prob_eq q m e

@[expose] public def mean (q : ℕ) := 2*floorRadius q / ((1-amp q)*amp q)

public theorem mean_sum (t : q.Prime) (e : 0 < j) :
    HasSum (fun m : ℕ ↦ m * prob q j m) ((j:ℝ)*mean q) := by
  have y := (Endpoint.deriv_series' (f:=low j) (fun z h ↦ low_analytic h j)
    (f_norm t)).div_const ((amp q:ℂ)^j)
  have b : ‖(4:ℂ)*floorRadius q‖ < 1 := by
    rw [norm_mul,Complex.norm_ofNat]
    linarith [f_norm t]
  have r := W_deriv b.le (by intro i;rw [i,norm_one] at b;exact b.false)
  have a := Complex.ofReal_ne_zero.mpr (a_pos t.pos).ne'
  have s : HasDerivAt (fun z : ℂ ↦ 4*z) 4 (floorRadius q) := by
    simpa using (hasDerivAt_id' (floorRadius q:ℂ)).const_mul 4
  have k := ((r.comp _ (h:=fun z : ℂ ↦ 4*z) s).fun_pow j).deriv
  change deriv (low j) _ = _ at k
  rw [comp_apply,W_floor t,root_floor t] at k
  have d : (floorRadius q:ℂ)*deriv (low j) (floorRadius q)/(amp q:ℂ)^j =
      ((j*mean q:ℝ):ℂ) := by
    rw [k,mean,←Nat.sub_add_cancel e]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [d] at y
  apply Complex.hasSum_ofReal.mp
  refine y.congr_fun fun m ↦ ?_
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,prob_eq q m e]
  ring

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
