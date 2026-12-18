module

public import MandelbrotArea.RadialSumLogRemainder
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
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The first reciprocal moment of the exact periodic points near the main center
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

public lemma divisor_reciprocal (p : 0 < n) (a : c ∉ forbidden n) :
    (∑ w ∈ fixed c n, w⁻¹) = ((quad c)^[n] 0)⁻¹ := by
  have d : mulAt c 0 n = 0 := by
    by_contra e
    exact point_nonzero e 0 p rfl
  have u : (periodPoly c n).eval 0 ≠ 0 := by
    rw [period_value,sub_zero]
    intro e
    exact nz_mul p a ((fixed_iff p).mpr e) d
  have s : (periodPoly c n).roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp
      ((card_regular p a).trans (period_count c p).symm)
  have t := (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero u
  rw [period_derivative,d,period_value,sub_zero,zero_sub,neg_div,one_div] at t
  unfold fixed Finset.sum
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr s,← neg_inj,t]
  simp only [one_div,zero_sub,inv_neg,← Multiset.sum_map_neg]

@[expose] public def normalized : ℕ → ℂ → ℂ
  | 0,_ => 1
  | i+1,c => 1+c*(normalized i c)^2

public lemma normalized_zero (i : ℕ) : normalized i 0 = 1 := by
  cases i <;> simp [normalized]

public lemma normalized_near (i : ℕ) : ContinuousAt (normalized i) 0 := by
  induction i with
  | zero => exact continuousAt_const
  | succ i ih => exact continuousAt_const.add (continuousAt_id.mul (ih.pow 2))

public lemma orbit_formula (c : ℂ) (i : ℕ) :
    (quad c)^[i+1] 0 = c * normalized i c := by
  induction i with
  | zero => simp [quad,normalized]
  | succ i ih =>
    rw [iterate_succ_apply',ih,quad,normalized]
    ring

@[expose] public def reciprocal (p : ℕ) (c : ℂ) :=
  (∑ z ∈ exactPoints c p, z⁻¹) - (if p = 1 then c⁻¹ else 0)

public theorem div_limit (t : 0 < p) :
    Tendsto (fun c ↦ ∑ q ∈ p.divisors, reciprocal q c) (𝓝[≠] (0:ℂ))
      (𝓝 (if p = 1 then 0 else -1)) := by
  have a : 1 ∈ p.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,t.ne'⟩
  have e : (fun c ↦ ∑ q ∈ p.divisors, reciprocal q c) =ᶠ[𝓝[≠] (0:ℂ)]
      fun c ↦ ((quad c)^[p] 0)⁻¹ - c⁻¹ := by
    filter_upwards [eventually_allowed t] with c h
    simp only [reciprocal,Finset.sum_sub_distrib,← decompose_points t,
      divisor_reciprocal t (h _ (dvd_refl _)),Finset.sum_ite_eq',ite_eq_left a]
  apply Tendsto.congr' e.symm
  rcases p with _|_|i
  · omega
  · simpa only [orbit_formula,normalized,mul_one,sub_self,ite_true] using
      (tendsto_const_nhds (x:=(0:ℂ)) (f:=𝓝[≠] (0:ℂ)))
  rw [ite_eq_right (by omega : i+1+1 ≠ 1)]
  have u := (normalized_near i).continuousWithinAt (s:={(0:ℂ)}ᶜ)
  have v := (normalized_near (i+1)).continuousWithinAt (s:={(0:ℂ)}ᶜ)
  rw [ContinuousWithinAt,normalized_zero] at u v
  have b := ((u.pow 2).neg).div v one_ne_zero
  rw [one_pow,div_one] at b
  apply b.congr'
  filter_upwards [v.eventually_ne one_ne_zero,self_mem_nhdsWithin] with c h d
  have j : c ≠ 0 := d
  rw [orbit_formula,Pi.div_apply]
  field_simp
  rw [normalized]
  ring

@[expose] public def mu (n : ℕ) := (ArithmeticFunction.moebius n:ℂ)

public lemma mu_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  unfold mu
  rw [← Int.cast_sum,← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  split_ifs <;> simp

public theorem reciprocal_limit (t : 0 < p) :
    Tendsto (reciprocal p) (𝓝[≠] (0:ℂ)) (𝓝 (mu p - if p = 1 then 1 else 0)) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    let F := fun q ↦ mu q - if q = 1 then 1 else 0
    have u := div_limit t
    have a : 1 ∈ p.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,t.ne'⟩
    have d : (∑ q ∈ p.divisors, F q) = if p = 1 then 0 else -1 := by
      simp only [F,Finset.sum_sub_distrib,mu_divisors,Finset.sum_ite_eq',ite_eq_left a]
      split_ifs <;> ring
    rw [← d,← Nat.cons_self_properDivisors t.ne',Finset.sum_cons] at u
    have v : Tendsto (fun c ↦ ∑ q ∈ p.properDivisors, reciprocal q c)
        (𝓝[≠] (0:ℂ)) (𝓝 (∑ q ∈ p.properDivisors, F q)) := by
      apply tendsto_finsetSum
      intro q h
      obtain ⟨s,r⟩ := Nat.mem_properDivisors.mp h
      exact ih _ r (Nat.pos_of_dvd_of_pos s t)
    have y := u.sub v
    simp only [Finset.sum_cons,add_sub_cancel_right] at y
    exact y

public theorem inverse_limit (t : 1 < p) :
    Tendsto (fun c ↦ ∑ z ∈ exactPoints c p, z⁻¹) (𝓝[≠] (0:ℂ)) (𝓝 (mu p)) := by
  have d := reciprocal_limit (by omega : 0 < p)
  unfold reciprocal at d
  simpa only [ite_eq_right t.ne',sub_zero] using d

end LogMean

end
end MandelbrotArea.Periods.RadialSum
