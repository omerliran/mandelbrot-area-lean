module

public import MandelbrotArea.RadialSumProductTop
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
# Polynomial continuation of coincidences in the normalized coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Product

open Susceptibility
open Lauricella (K)

open scoped Classical
open Moving (table)

@[expose] public def mix (A C : ℕ → ℂ) (a : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), A i * ((-a)^(n-i)* C (n-i)) * (n.choose i:ℂ)

public lemma mix_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {A C : ℕ → ℂ}
    {u : ι → ℂ} {v : κ → ℂ} (h : ∀ i, A i = ∑ t, u t^i) (e : ∀ i, C i = ∑ t, v t^i)
    (a : ℂ) (n : ℕ) :
    mix A C a n = ∑ t : ι × κ, (u t.1-a*v t.2)^n := by
  symm
  simp only [mix,sub_eq_add_neg,← neg_mul,add_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h,e,Fintype.sum_prod_type,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]

@[expose] public def constant (D : ℕ) (Q : ℕ → ℂ) := table Q (D+1) D

public lemma constant_iff {ι : Type*} [Fintype ι] (G : ι → ℂ) (Q : ℕ → ℂ)
    (v : ∀ n, Q n = ∑ u, G u ^ n) :
    constant (Fintype.card ι) Q = 0 ↔ ∃ u, G u = 0 := by
  rw [constant,Moving.stable G Q v (Nat.lt_succ_self _) le_rfl,Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero,Moving.monicPart,Lagrange.eval_nodal,Finset.prod_eq_zero_iff]
  simp

public theorem table_analytic {Q : ℂ → ℕ → ℂ} (h : ∀ n, AnalyticAt ℂ (fun x ↦ Q x n) z)
    (n i : ℕ) : AnalyticAt ℂ (fun x ↦ table (Q x) n i) z := by
  induction n generalizing i with
  | zero => exact analyticAt_const
  | succ n ih =>
    by_cases t : i = 0
    · simp only [table,ite_eq_left t]; exact analyticAt_const
    simp only [table,ite_eq_right t]
    apply AnalyticAt.div_const
    apply AnalyticAt.neg
    exact Finset.analyticAt_fun_sum _ fun j _ ↦ (ih j).mul (h _)

@[expose] public def differences (p q : ℕ) (a z : ℂ) :=
  mix (fun n ↦ scaled p q (max p q) n z) (fun n ↦ scaled q p (max p q) n z) a

public theorem polynomial (p q : ℕ) (a : ℂ) :
    AnalyticOnNhd ℂ
      (fun z ↦ constant (Fintype.card (Node p × Node q)) (differences p q a z)) univ := by
  intro z _
  apply table_analytic
  intro n
  unfold differences mix
  exact Finset.analyticAt_fun_sum _ fun _ _ ↦
    ((analytic _ _ _ _ _).fun_mul (analyticAt_const.fun_mul (analytic _ _ _ _ _))).fun_mul analyticAt_const

public theorem transport (t : 0 < p) (u : 0 < q) (a : ℂ) (i : Node p) (j : Node q)
    (e : ∀ z : ℂ, ‖z‖ < 1 → extended i.val z = a*extended j.val z) :
    top p q (max p q) = a^(p*q)*top q p (max p q) := by
  let T := Fintype.card (Node p × Node q)
  let F := fun z ↦ constant T (differences p q (a^(p*q)) z)
  have y : F = (fun _ ↦ 0) := by
    refine (polynomial p q (a^(p*q))).eq_of_eventuallyEq
      (fun _ _ ↦ analyticAt_const) (z₀:=(2:ℂ)) ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < ‖(2:ℂ)‖))] with z h
    have b : 1 < ‖z‖ := h
    have v := mix_eq (scaled_eq t (le_max_right p q) b.le)
      (scaled_eq u (le_max_left p q) b.le) (a^(p*q))
    refine (constant_iff _ _ v).mpr ⟨(i,j),?_⟩
    dsimp only
    rw [e z⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ b),mul_pow,mul_comm q p]
    ring
  have d := mix_eq (at_zero t u (le_max_right p q))
    (at_zero u t (le_max_left p q)) (a^(p*q))
  obtain ⟨_,h⟩ := (constant_iff _ _ d).mp (congrFun y 0)
  exact sub_eq_zero.mp h

public theorem homothety (a : ℂ) (b : a ≠ 0)
    (e : ∀ z : ℂ, ‖z‖ < 1 → extended U z = a*extended V z) :
    period U = period V ∧ a^(period U * period V) = 1 := by
  let i : Node (period U) := ⟨U,Collar.mem_block.mpr rfl⟩
  let j : Node (period V) := ⟨V,Collar.mem_block.mpr rfl⟩
  have h := transport (period_pos U) (period_pos V) a i j e
  rw [top,top] at h
  rcases lt_trichotomy (period U) (period V) with l|l|l
  · rw [max_eq_right l.le,ite_eq_left rfl,ite_eq_right l.ne,mul_zero] at h
    exact (pow_ne_zero _ (inv_ne_zero (by norm_num : (-4:ℂ) ≠ 0)) h).elim
  · rw [l,max_self,ite_eq_left rfl] at h
    refine ⟨l,?_⟩
    rw [l]
    exact mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero (by norm_num : (-4:ℂ) ≠ 0)))
      (h.symm.trans (one_mul _).symm)
  rw [max_eq_left l.le,ite_eq_right l.ne,ite_eq_left rfl] at h
  exact (mul_ne_zero (pow_ne_zero _ b)
    (pow_ne_zero _ (inv_ne_zero (by norm_num : (-4:ℂ) ≠ 0))) h.symm).elim

public theorem positive (b : 0 < r)
    (e : ∀ z : ℂ, ‖z‖ < 1 → extended U z = r*extended V z) :
    U = V ∧ r = 1 := by
  have h := (homothety (U:=U) (V:=V) r (by exact_mod_cast b.ne') e).2
  have v : r^(period U * period V) = (1:ℝ)^(period U * period V) := by
    rw [one_pow]; exact_mod_cast h
  have t := (pow_left_inj₀ b.le zero_le_one
    (Nat.mul_pos (period_pos U) (period_pos V)).ne').mp v
  refine ⟨?_,t⟩
  have a := e 0 (by simp)
  rw [t,Complex.ofReal_one,one_mul] at a
  exact (Spectrum.univocal (by simp) (by simp) a).1

end TracePair.Product

end
end MandelbrotArea.Periods.RadialSum
