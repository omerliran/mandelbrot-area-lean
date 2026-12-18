module

public import MandelbrotArea.RadialSumComparePolar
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
# All remaining channel errors at fixed linear offsets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma error_bound (t : Frame q r) (e : 0 < d) (k : ℕ) :
    ‖Band.error q r d k‖ ≤ (1/4:ℝ)^k * (π * ((↑(q*d):ℝ)^2 * (1200 * cost q r))) := by
  have l := cost_nonneg q r
  rcases Nat.eq_zero_or_pos k with a|u
  · simp only [Band.error,a,Nat.cast_zero,mul_zero,zero_mul,norm_zero]
    positivity
  rw [Band.error,norm_mul,norm_mul (scaleAt q ^ _ * _),norm_mul (scaleAt q ^ _),
    Complex.norm_natCast,mul_left_comm]
  have y : ‖scaleAt q ^ (q*d*k)‖ * (k:ℝ) ≤ (1/4:ℝ)^k :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num :
      (1:ℝ) ≤ 2) (n:=d))).trans (tiny t.prime e u)
  exact mul_le_mul y (mul_le_mul (Band.multiplier_bound _ _ _)
    (residue_bound t e u) (norm_nonneg _) Real.pi_pos.le) (by positivity) (by positivity)

public lemma residual_sum (t : Frame q r) (e : 0 < d) :
    ‖∑' k, Band.error q r d k‖ ≤ 2400*π*(↑(q*d):ℝ)^2*cost q r := by
  have b := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_right (π * ((↑(q*d):ℝ)^2 * (1200 * cost q r)))
  have y := Summable.of_norm_bounded b.summable (error_bound t e)
  refine (norm_tsum_le_tsum_norm y.norm).trans
    ((y.norm.tsum_le_tsum (error_bound t e) b.summable).trans ?_)
  rw [b.tsum_eq]
  have := cost_nonneg q r
  exact (mul_le_mul_of_nonneg_right (by norm_num : (1-1/4:ℝ)⁻¹ ≤ 2) (by positivity :
    0 ≤ π * ((↑(q*d):ℝ)^2 * (1200 * cost q r)))).trans_eq (by ring)

public theorem residual_eq (t : Frame q r) (e : 0 < d) :
    Deform.moment (q*d) (inverseMoment (q+r-1)) (Deform.radius q) 1 -
      (if d=1 then Band.center q r else 0) =
      (∑' k, Band.error q r d k) + Deform.boundary (q+r-1) (q*d) (scaleAt q) := by
  have y := (Deform.group_sum (q+r-1) (q*d) (radius_inside t.pos) (norm_one (α:=ℂ))).add
    (hasSum_ite_eq 1 (-(if d=1 then Band.center q r else 0)))
  have b := (y.congr_fun (g:=Band.error q r d) (Band.residue_source q r e)).tsum_eq
  rw [b,scaleAt]
  ring

@[expose] public def budget (q r L : ℕ) :=
  2500*π*(q:ℝ)^(4*L)*(↑(q+r):ℝ)^4*cost q r

public lemma budget_nonneg (q r L : ℕ) : 0 ≤ budget q r L := by
  have := cost_nonneg q r
  unfold budget
  positivity

public lemma combine (t : Frame q r) (y : n ≤ (q+r)^2) :
    2400*π*(n:ℝ)^2*cost q r +
      π*(72*(q:ℝ)^(4*L)*(↑(q+r):ℝ)^2*cost q r) ≤ budget q r L := by
  have a : (n:ℝ)^2 ≤ (↑(q+r):ℝ)^4 := by
    rw [show 4=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast y) 2
  have b : (↑(q+r):ℝ)^2 ≤ (↑(q+r):ℝ)^4 :=
    pow_le_pow_right₀ (by exact_mod_cast t.total) (by decide)
  have c : (n:ℝ)^2 ≤ (q:ℝ)^(4*L)*(↑(q+r):ℝ)^4 :=
    a.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast t.pos)))
  have h := cost_nonneg q r
  rw [budget]
  linarith only [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ π*cost q r),
    mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ π*(q:ℝ)^(4*L)*cost q r),
    (by positivity : 0 ≤ π*(q:ℝ)^(4*L)*(↑(q+r):ℝ)^4*cost q r)]

public theorem channel_bound (t : Frame q r) (l : q+r ≤ L*q) (a : n ≤ (q+r)^2) :
    ‖channelAt q n (Inner.power (q+r)) - (if n=q then Band.center q r else 0)‖ ≤
      budget q r L := by
  have g := budget_nonneg q r L
  rw [channelAt]
  split
  next h =>
    obtain ⟨d,rfl⟩ := h
    rcases Nat.eq_zero_or_pos d with b|e
    · simp [b,Deform.moment,t.prime.ne_zero.symm,g]
    have y : q*d=q ↔ d=1 := by
      conv_lhs => rhs;rw [←mul_one q]
      exact Nat.mul_left_cancel_iff t.pos
    have i : Inner.power (q+r) = inverseMoment (q+r-1) := by
      funext c
      rw [Inner.power,inverseMoment,show q+r-1+2=q+r+1 by have := t.pos;omega]
    simp only [i,y,residual_eq t e]
    exact ((norm_add_le _ _).trans (add_le_add (residual_sum t e)
      (boundary_bound t l (dvd_mul_right _ _) (Nat.mul_pos t.pos e)))).trans (combine t a)
  next h =>
    have u : n ≠ q := fun a ↦ h (a ▸ dvd_refl q)
    rw [ite_eq_right u,sub_zero,norm_zero]
    exact g

public theorem sum_bound (t : Frame q r) (l : q+r ≤ L*q) :
    ‖Band.total q r - Band.center q r‖ ≤
      5000*π*(q:ℝ)^(4*L)*(↑(q+r):ℝ)^6*cost q r := by
  let f := fun n ↦ channelAt q n (Inner.power (q+r)) - if n=q then Band.center q r else 0
  have y : HasSum f (Band.total q r - Band.center q r) :=
    (Inner.summable t.prime (q+r)).hasSum.sub (hasSum_ite_eq q (Band.center q r))
  have i : q ≤ (q+r)^2 := by
    rw [sq]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ t.total)
  have a (n : ℕ) (e : n ∉ Finset.range ((q+r)^2+1)) : f n = 0 := by
    have h := Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e))
    unfold f
    rw [Inner.cut t.prime h,ite_eq_right (by omega : n ≠ q),sub_zero]
  rw [← y.tsum_eq,tsum_eq_sum a]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ e ↦
    channel_bound t l (Nat.le_of_lt_succ (Finset.mem_range.mp e))))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one,Nat.cast_pow]
  have u : (1:ℝ) ≤ (↑(q+r):ℝ)^2 := one_le_pow₀ (by exact_mod_cast t.total)
  refine (mul_le_mul_of_nonneg_right (by linarith : (↑(q+r):ℝ)^2+1 ≤ 2*(↑(q+r):ℝ)^2)
    (budget_nonneg q r L)).trans_eq ?_
  rw [budget]
  ring

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
