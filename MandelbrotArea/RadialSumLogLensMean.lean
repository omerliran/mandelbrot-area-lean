module

public import MandelbrotArea.RadialSumLogTest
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
# The missing Möbius terms leave exactly the odd orders above one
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

public theorem lens_admissible : Test.Admissible lens := fun _ ↦ lens_schur

public lemma lens_rate (U : ↑components) (t : 1 < period U) (i : ℕ) :
    coeff (Test.rate lens U) i =
      27/44 * coeff (logRate U) i + 9/88 * coeff (doubleRate U) i := by
  have b := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have c := (pole_analytic (chart_ne t (by simp : ‖(0:ℂ)‖ < 1)).symm).comp b
  have d : AnalyticAt ℂ (logRate U) 0 := c.fun_mul b.deriv
  have a : AnalyticAt ℂ (doubleRate U) 0 := (c.fun_mul c).fun_mul b.deriv
  have e : Test.rate lens U = fun w ↦ 27/44 * logRate U w + 9/88 * doubleRate U w := by
    funext w
    rw [Test.rate,lens,logRate,doubleRate,pole]
    ring
  rw [e,coeff_add (analyticAt_const.fun_mul d) (analyticAt_const.fun_mul a),
    Reversion.scale d,Reversion.scale a]

public theorem lens_block (t : 1 < p) (u : 0 < k) :
    ∑ U ∈ Collar.block p, Test.entry lens U (k-1) =
      (count p:ℂ) * (18/11 * mean (p*k)) - 9/88 * (2:ℂ)⁻¹^(p*k) * mu p := by
  have d : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have f : (k:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  have e := log_sum t u
  have z := (eq_div_iff d).mpr ((mul_comm _ _).trans e)
  unfold Test.entry
  rw [← Finset.sum_div,
    Finset.sum_congr (s₂:=Collar.block p)
      (g:=fun U ↦ 27/44 * coeff (logRate U) (k-1) + 9/88 * coeff (doubleRate U) (k-1)) rfl
      (fun U h ↦ lens_rate U (by rwa [Collar.mem_block.mp h]) _),
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,double_sum t u,z,
    ← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel u,mean]
  push_cast
  field_simp
  ring

public theorem sum_mu (n : ℕ) :
    ∑ p ∈ periods n, mu p = if 2 < n ∧ ¬ 2 ∣ n then -1 else 0 := by
  by_cases h : n = 0
  · simp [h,periods]
  have a : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,h⟩
  have b : 2 ∈ n.divisors ↔ 2 ∣ n := by simp [Nat.mem_divisors,h]
  have e : ∑ p ∈ n.divisors, mu p = (∑ p ∈ periods n, mu p) +
      (∑ p ∈ n.divisors, if p = 1 then 1 else 0) -
      ∑ p ∈ n.divisors, if p = 2 then 1 else 0 := by
    rw [periods,Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have q := Nat.pos_of_mem_divisors hp
    rcases lt_or_ge 2 p with u|u
    · simp [u,u.ne',show p ≠ 1 by omega]
    rcases show p = 1 ∨ p = 2 by omega with rfl|rfl <;>
      norm_num [mu,ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  rw [mu_divisors,Finset.sum_ite_eq',Finset.sum_ite_eq',ite_eq_left a] at e
  simp only [b] at e
  split_ifs at * <;> first | omega | linear_combination -e

@[expose] public def delta (n : ℕ) : ℝ :=
  if 2 < n ∧ ¬ 2 ∣ n then 9/88 * (2:ℝ)⁻¹^n else 0

public theorem lens_sum (n : ℕ) :
    ∑ U ∈ row n, Test.channel lens n U =
      ((row n).card:ℂ) * (18/11 * mean n) + delta n := by
  have e : ∑ U ∈ row n, Test.channel lens n U =
      ∑ p ∈ periods n, ((count p:ℂ) * (18/11 * mean n) - 9/88 * (2:ℂ)⁻¹^n * mu p) := by
    rw [row,Finset.sum_biUnion (separate n)]
    refine Finset.sum_congr rfl fun p h ↦ ?_
    obtain ⟨v,r⟩ := Finset.mem_filter.mp h
    obtain ⟨d,t⟩ := Nat.mem_divisors.mp v
    have l := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero t) d) (Nat.pos_of_mem_divisors v)
    have b := lens_block (by omega : 1 < p) l
    rw [Nat.mul_div_cancel' d] at b
    exact (Finset.sum_congr rfl (fun U y ↦ by rw [Test.channel,Collar.mem_block.mp y])).trans b
  rw [e,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum,
    ← row_count,sum_mu,delta]
  split_ifs <;> push_cast <;> ring

public lemma row_positive (t : 2 < n) : 0 < (row n).card := by
  have h := count_formula (by omega : 0 < n)
  have a : 2^2 ≤ (2:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  split_ifs at h <;> omega

@[expose] public def lensMean (n : ℕ) := 18/11 * mean n + delta n / (row n).card

public theorem lens_mean : Test.HasMean lens lensMean := by
  intro n
  rw [lens_sum,lensMean]
  push_cast
  rw [mul_add]
  by_cases h : 2 < n
  · rw [mul_div_cancel₀ _ (show ((row n).card:ℂ) ≠ 0 by exact_mod_cast (row_positive h).ne')]
  simp [delta,h]

public lemma lens_mass (n : ℕ) : Test.mass lensMean n =
    324/121 * mass n + 36/11 * mean n * delta n +
      (delta n)^2 / ((row n).card:ℝ) := by
  rw [Test.mass,lensMean,mass]
  by_cases t : 2 < n
  · have d : ((row n).card:ℝ) ≠ 0 := by exact_mod_cast (row_positive t).ne'
    field_simp
    ring
  simp only [delta,t,false_and,ite_false]
  ring

end LogMean

end
end MandelbrotArea.Periods.RadialSum
