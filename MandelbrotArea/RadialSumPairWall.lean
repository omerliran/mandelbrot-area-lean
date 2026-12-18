module

public import MandelbrotArea.RadialSumPairOdd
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
# Divisor cancellation at the critical degree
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

/-- Signed contribution for even periods, normalized to be an integer. -/
@[expose] public def sign (p : ℕ) :=
  if Even p then (-4:ℂ)^(p/2) * chartPower p 1 (p/2) else 0

public theorem sign_double (q : ℕ) :
    sign (2*q) = (-4:ℂ)^q * chartPower (2*q) 1 q := by
  rw [sign,ite_eq_left (even_two_mul _),Nat.mul_div_cancel_left _ (by decide)]

public theorem term (t : 0 < p) (u : 0 < k) (b : p*k = 2*m) :
    (-4:ℂ)^m * chartPower p k m =
      sign p + if p ∣ m then (Arithmetic.count p:ℂ) - sign p else 0 := by
  by_cases h : p ∣ m
  · obtain ⟨d,rfl⟩ := h
    have l : k = 2*d := Nat.eq_of_mul_eq_mul_left t (by rw [b]; ring)
    subst k
    rw [midpoint t (by omega),ite_eq_left (dvd_mul_right _ _),inv_pow,mul_left_comm,
      mul_inv_cancel₀ (by norm_num)]
    ring
  have no : ¬Even k := by
    rintro ⟨d,e⟩
    exact h ⟨d,by apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2); rw [← b,e]; ring⟩
  have v : Even p := (Nat.even_mul.mp (show Even (p*k) by rw [b]; exact even_two_mul _)).resolve_right no
  obtain ⟨q,y⟩ := v
  have r : p = 2*q := by omega
  obtain ⟨d,rfl⟩ := Nat.not_even_iff_odd.mp no
  have j : m = q*(2*d+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← b,r]
    ring
  rw [ite_eq_right h,add_zero,j,odd t r,inv_pow]
  rw [show q*(2*d+1) = q+p*d by rw [r]; ring,pow_add]
  rw [r,sign_double]
  field_simp

public theorem total (v : 0 < m) :
    ∑ p ∈ (2*m).divisors, chartPower p (2*m/p) m = 0 := by
  have u : 0 < 2*m := by omega
  have e : m-1 < 2*m-1 := by omega
  have t := power_trace e.le
  rw [ite_eq_right e.ne,Nat.sub_add_cancel u,Nat.sub_add_cancel v,decompose_centers u] at t
  refine (Finset.sum_congr rfl ?_).trans t
  intro p _
  rw [centers_eq,Finset.sum_image Tip.inject_central.injOn,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Tip.length_eq,Collar.mem_block.mp U.property]

public theorem shift (v : 0 < m) :
    ∑ p ∈ (2*m).divisors, sign p = ∑ p ∈ m.divisors, sign (2*p) := by
  symm
  apply Finset.sum_of_injOn (fun i ↦ 2*i)
  · exact (show Injective (fun i : ℕ ↦ 2*i) by intro x y h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h).injOn
  · intro i a
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors a),by omega⟩
  · intro i a h
    apply ite_eq_right
    rintro ⟨j,b⟩
    have e : 2*j = i := by omega
    have d := Nat.dvd_of_mem_divisors a
    rw [← e] at d
    exact h ⟨j,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide) d,v.ne'⟩,e⟩
  · exact fun _ _ ↦ rfl

public theorem recursion_sum (t : 0 < m) :
    ∑ d ∈ m.divisors, sign (2*d) =
      ∑ d ∈ m.divisors, (sign d - (Arithmetic.count d:ℂ)) := by
  have e := congrArg (fun z ↦ (-4:ℂ)^m * z) (total t)
  rw [mul_zero,Finset.mul_sum] at e
  have a (p : ℕ) (l : p ∈ (2*m).divisors) :
      (-4:ℂ)^m * chartPower p (2*m/p) m =
        sign p + if p ∣ m then (Arithmetic.count p:ℂ) - sign p else 0 := by
    have f := Nat.dvd_of_mem_divisors l
    have b := Nat.mul_div_cancel' f
    have u : 0 < 2*m/p := Nat.div_pos (Nat.le_of_dvd (by omega) f)
      (Nat.pos_of_dvd_of_pos f (by omega))
    exact term (Nat.pos_of_dvd_of_pos f (by omega)) u b
  have s : (2*m).divisors.filter (fun p ↦ p ∣ m) = m.divisors := by
    ext p
    rw [Finset.mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2,t.ne'⟩,fun h ↦ ⟨⟨dvd_mul_of_dvd_right h.1 _,by omega⟩,h.1⟩⟩
  rw [Finset.sum_congr rfl a,Finset.sum_add_distrib,shift t,
    ← Finset.sum_filter,s,Finset.sum_sub_distrib] at e
  rw [Finset.sum_sub_distrib]
  linear_combination e

public theorem recursion (t : 0 < p) :
    sign (2*p) = sign p - (Arithmetic.count p:ℂ) :=
  divisor_unique (F:=fun d ↦ sign (2*d)) (G:=fun d ↦ sign d - (Arithmetic.count d:ℂ))
    t (fun _ i ↦ recursion_sum (Nat.pos_of_dvd_of_pos i t)) (dvd_refl _)

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
