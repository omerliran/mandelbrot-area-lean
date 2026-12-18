module

public import MandelbrotArea.RadialSumCorrected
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
/-!
# The Fourier transform of the satellite area weights
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

/-- Negative third power divisor sum, with its infinite value at zero. -/
@[expose] public def divisorSum (n : ℕ) :=
  if n = 0 then apery else ∑ d ∈ n.divisors, 1/(d:ℝ)^3

@[expose] public def harmonic (n : ℕ) := divisorSum n / fourth - 1

public lemma divisor_formula (n : ℕ) :
    HasSum (fun d : ℕ ↦ if d ∣ n then 1/(d:ℝ)^3 else 0) (divisorSum n) := by
  rcases n.eq_zero_or_pos with rfl|h
  · simpa [divisorSum] using third_value
  rw [divisorSum,ite_eq_right h.ne']
  have e : (∑ d ∈ n.divisors, 1/(d:ℝ)^3) =
      ∑ d ∈ n.divisors, if d ∣ n then 1/(d:ℝ)^3 else 0 := by
    exact Finset.sum_congr rfl fun _ d ↦ (ite_eq_left (Nat.mem_divisors.mp d).1).symm
  rw [e]
  exact hasSum_sum_of_ne_finset_zero fun d y ↦
    ite_eq_right (fun t ↦ y (Nat.mem_divisors.mpr ⟨t,h.ne'⟩))

public lemma roots_moment (h : 0 < q) (n : ℕ) :
    (∑ i ∈ Finset.range q, (rotor q ^ i)^n) =
      if q ∣ n then (q:ℂ) else 0 := by
  simp_rw [fun i ↦ pow_right_comm (rotor q) i n]
  split
  next a =>
    rw [((primitive h).pow_eq_one_iff_dvd n).mpr a]
    simp
  next a =>
    rw [geom_sum_eq (mt ((primitive h).pow_eq_one_iff_dvd n).mp a),
      pow_right_comm,(primitive h).pow_eq_one,one_pow,sub_self,zero_div]

public lemma width_sum (h : 0 < q) (n : ℕ) :
    (∑ w ∈ nontrivial q, 2*slope (w^n)) =
      q - if q ∣ n then (q:ℝ) else 0 := by
  have t := sum_turns h (fun w ↦ 2*slope (w^n))
  rw [show 2*slope ((1:ℂ)^n) = 0 by simp [slope],zero_add] at t
  rw [t]
  have b (i : ℕ) : 2*slope ((rotor q ^ i)^n) = 1 - ((rotor q ^ i)^n).re := by
    rw [slope_eq (by rw [norm_pow,unit h i,one_pow])]
    ring
  simp_rw [b]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    ← Complex.re_sum,roots_moment h]
  split <;> simp

public theorem widths (n : ℕ) :
    HasSum (fun w : Turn ↦ weight w * (2*slope (w.val^n))) ((apery-divisorSum n)/fourth) := by
  apply primitive_filter (F:=fun w ↦ 2*slope (w^n)) (fun w ↦ by unfold slope; positivity)
  refine (third_value.sub (divisor_formula n)).congr_fun ?_
  intro q
  rcases q.eq_zero_or_pos with rfl|h
  · simp
  rw [width_sum h]
  split <;> simp
  field_simp

public theorem cosines (n : ℕ) :
    HasSum (fun w : Turn ↦ weight w * (w.val^n).re) (harmonic n) := by
  have e : harmonic n = factor - ((apery-divisorSum n)/fourth) := by
    rw [harmonic,factor]
    have p := positive
    field_simp
    ring
  rw [e]
  refine (weights.sub (widths n)).congr_fun fun w ↦ ?_
  have h : ‖w.val‖ = 1 := (IsPrimitiveRoot.orderOf _).norm'_eq_one
    (zero_lt_one.trans w.property).ne'
  rw [slope_eq (by rw [norm_pow,h,one_pow])]
  ring

public lemma unit_norm (w : Turn) : ‖w.val‖ = 1 :=
  (IsPrimitiveRoot.orderOf _).norm'_eq_one (zero_lt_one.trans w.property).ne'

public lemma mirror_order (z : ℂ) : orderOf (conj z) = orderOf z :=
  IsPrimitiveRoot.iff_orderOf.mp ((IsPrimitiveRoot.orderOf z).map_of_injective
    (f:=starRingEnd ℂ) star_injective)

@[expose] public def mirror : Turn ≃ Turn where
  toFun w := ⟨conj w.val,by change 1 < orderOf (conj w.val); rw [mirror_order]; exact w.property⟩
  invFun w := ⟨conj w.val,by change 1 < orderOf (conj w.val); rw [mirror_order]; exact w.property⟩
  left_inv _ := Subtype.ext (star_star _)
  right_inv _ := Subtype.ext (star_star _)

public lemma weight_nonnegative (w : Turn) : 0 ≤ weight w := by unfold weight; positivity

public theorem characters (n : ℕ) :
    HasSum (fun w : Turn ↦ (weight w : ℂ)*w.val^n) (harmonic n : ℂ) := by
  let f : Turn → ℂ := fun w ↦ (weight w : ℂ)*w.val^n
  have e : Summable f := by
    apply Summable.of_norm_bounded weights.summable
    intro w
    simp [f,norm_pow,unit_norm,Real.norm_of_nonneg (weight_nonnegative w)]
  have b (w : Turn) : f (mirror w) = conj (f w) := by
    change (1/(orderOf (conj w.val):ℝ)^4 : ℝ) * (conj w.val)^n = _
    rw [mirror_order]
    simp [f,weight]
  have j : HasSum (fun w ↦ conj (f w)) (∑' w, f w) := by
    refine (mirror.hasSum_iff.mpr e.hasSum).congr_fun fun w ↦ ?_
    exact (b w).symm
  have t := congrArg Complex.im (e.hasSum.unique (Complex.hasSum_conj.mp j))
  rw [Complex.conj_im] at t
  have i : (∑' w, f w).im = 0 := by linarith
  have r : (∑' w, f w).re = harmonic n := by
    exact (Complex.hasSum_re e.hasSum).unique ((cosines n).congr_fun fun w ↦ by simp [f])
  exact e.hasSum_iff.mpr (Complex.ext r i)

end Affine

end
end MandelbrotArea.Periods.RadialSum
