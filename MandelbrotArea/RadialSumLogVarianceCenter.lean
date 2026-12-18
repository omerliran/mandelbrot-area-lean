module

public import MandelbrotArea.RadialSumLogGapChannel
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
# The centered affine coordinate has a Möbius trace on each exact-period block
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

namespace Variance

/-- This disk bound follows from the second point of the critical orbit. -/
@[expose] public def affine (c : ℂ) := (2*c+1)/3

public theorem affine_bound (h : c ∈ M) : ‖affine c‖ ≤ 1 := by
  have e : ‖c^2+c‖ ≤ 2 := critical_bound h 1
  have b := norm_add_le (4*(c^2+c)) 1
  rw [show 4*(c^2+c)+1=(2*c+1)^2 by ring,norm_pow,norm_mul,Complex.norm_ofNat,norm_one] at b
  rw [affine,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num),one_mul]
  nlinarith

public theorem affine_admissible : Test.Admissible affine := by
  intro U _
  constructor
  · intro w h
    have b := analyticChart U (mem_ball_zero_iff.mp h)
    exact (((analyticAt_const.fun_mul b).fun_add analyticAt_const).fun_div analyticAt_const
      (by norm_num : (3:ℂ) ≠ 0)).differentiableAt.differentiableWithinAt
  exact fun w h ↦ affine_bound (component_sub U (Spectrum.inside U (mem_ball_zero_iff.mp h)))

open Polynomial CenterCount in
public lemma subleading (n : ℕ) : (poly (n+1) 0).nextCoeff = (2:ℂ)^n := by
  have s (n : ℕ) : poly (n+1) 0 = poly n 0 ^ 2 + X := by
    rw [poly,poly,gleason,Polynomial.map_add,Polynomial.map_pow,map_X]
  induction n with
  | zero =>
    rw [nextCoeff,(CenterCount.degree (Nat.zero_le _)).2]
    norm_num [s,poly,gleason]
  | succ n ih =>
    let p := poly (n+1) 0
    have e : p.Monic := (CenterCount.degree (Nat.zero_le _)).1
    have d : 2 ≤ p.natDegree := by
      unfold p
      rw [(CenterCount.degree (Nat.zero_le _)).2]
      exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.succ_ne_zero _)
    have a : (poly (n+1+1) 0).nextCoeff = (p^2).nextCoeff := by
      have l : 3 < (p^2).natDegree := by rw [natDegree_pow]; omega
      have b : (X:ℂ[X]).natDegree < (p^2).natDegree := by rw [natDegree_X]; omega
      rw [s,nextCoeff,show poly (n+1) 0 = p from rfl,
        natDegree_add_eq_left_of_natDegree_lt b,nextCoeff,Polynomial.coeff_add,
        Polynomial.coeff_X,ite_eq_right (by omega : 1 ≠ (p^2).natDegree-1),add_zero]
    rw [a,e.nextCoeff_pow,nsmul_eq_mul,show p.nextCoeff = _ from ih,pow_succ']
    norm_num

public theorem center_sum (n : ℕ) :
    ∑ a ∈ Susceptibility.roots n, affine a.val = if n+1 = 1 then 1/3 else 0 := by
  rw [← Finset.sum_image (f:=affine) (g:=Subtype.val)
    (show InjOn (Subtype.val : ↑centers → ℂ) ↑(Susceptibility.roots n)
    from Subtype.val_injective.injOn),image_roots]
  have d : (∑ z ∈ CenterCount.params n 0, z) = -(CenterCount.poly n 0).nextCoeff := by
    rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
      (CenterCount.degree (Nat.zero_le _)).1,neg_neg]
    unfold CenterCount.params Finset.sum
    rw [Multiset.toFinset_val,(CenterCount.nodup (Nat.zero_le _)).dedup,Multiset.map_id']
  simp only [affine,← Finset.sum_div,Finset.sum_add_distrib,
    Finset.sum_const,CenterCount.card (Nat.zero_le _),nsmul_eq_mul]
  rw [← Finset.mul_sum,d]
  cases n with
  | zero => norm_num [CenterCount.poly,gleason,Polynomial.nextCoeff]
  | succ n =>
    rw [subleading,ite_eq_right (by omega : n+1+1 ≠ 1)]
    push_cast
    ring

public theorem block_trace (t : 0 < p) :
    ∑ U ∈ Collar.block p, affine (central U).val = mu p / 3 := by
  have e (q : ℕ) (l : q ∣ p) :
      (∑ d ∈ q.divisors, ∑ U ∈ Collar.block d, affine (central U).val) =
      ∑ d ∈ q.divisors, mu d / 3 := by
    have v := Nat.pos_of_dvd_of_pos l t
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
    have y := center_sum m
    have g := decompose_centers v (fun a ↦ affine a.val)
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at g
    rw [g] at y
    simp only [TracePair.Means.centers_eq,Finset.sum_image Tip.inject_central.injOn] at y
    rw [Nat.succ_eq_add_one,← Finset.sum_div,mu_divisors,y]
    split_ifs <;> ring
  exact divisor_unique
    (F:=fun d ↦ ∑ U ∈ Collar.block d, affine (central U).val) (G:=fun d ↦ mu d/3)
    t e (dvd_refl p)

@[expose] public def multiplier (U : ↑components) (w : ℂ) := affine (extended U w)

public lemma origin (U : ↑components) :
    coeff (multiplier U) 0 = affine (central U).val := by
  rw [Reversion.zero,multiplier,← (Tip.near_center U).eq_of_nhds,(inverseBranch _).center]

public lemma higher (U : ↑components) (i : ℕ) :
    coeff (multiplier U) (i+1) = 2/3 * coeff (extended U) (i+1) := by
  have a := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have e : multiplier U = fun w ↦ (2/3)*extended U w + 1/3 := by
    funext w
    rw [multiplier,affine]
    ring
  rw [e,coeff_add (analyticAt_const.fun_mul a) analyticAt_const,Reversion.scale a,
    Gap.const_coeff,add_zero]

public theorem multiplier_sum (t : 2 < p) (i : ℕ) :
    ∑ U ∈ Collar.block p, coeff (multiplier U) i = if i = 0 then mu p / 3 else 0 := by
  cases i with
  | zero =>
    simp only [origin,ite_true]
    exact block_trace (by omega)
  | succ i =>
    simp only [higher,ite_eq_right (Nat.succ_ne_zero i)]
    have a := modes_sum t i
    have v : (i+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have e (U : ↑components) :
        Affine.modes U i = (i+1:ℂ) * coeff (extended U) (i+1) := Reversion.diff _ _
    simp_rw [e] at a
    rw [← Finset.mul_sum] at a
    rw [← Finset.mul_sum,(mul_eq_zero.mp a).resolve_left v,mul_zero]

end Variance

end LogMean

end
end MandelbrotArea.Periods.RadialSum
