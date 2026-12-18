module

public import MandelbrotArea.RadialSumTipPowers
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
# The complete energy of the means in the tip-weighted rows
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Tip

open RadialSum.Affine Spectrum Susceptibility

@[expose] public def signal (n : ℕ) (U : ↑components) :=
  if 3 ≤ period U then channel n U else 0

@[expose] public def mean (n : ℕ) := (1-(n:ℝ))/(128*16^n)

@[expose] public def mass (n : ℕ) := ((n:ℝ)-1)^2/(4096*128^n)

@[expose] public def variation (n : ℕ) :=
   ∑ U ∈ families (n+3), ‖signal n U - (mean n : ℂ)‖^2

@[expose] public def density (n : ℕ) :=
   ∑ U ∈ families (n+3), ‖signal n U‖^2

public theorem signals (n : ℕ) : (∑ U ∈ families (n+3), signal n U) =
    ((families (n+3)).card:ℂ) * mean n := by
  classical
  have d : first ∈ families (n+3) :=
    (families_iff (by omega : 0 < n+3)).mpr (by rw [first_period]; exact one_dvd _)
  have e : ∑ U ∈ (families (n+3)).erase first, signal n U =
      ∑ U ∈ (families (n+3)).erase first, channel n U := by
    refine Finset.sum_congr rfl fun U h ↦ ?_
    obtain ⟨v,y⟩ := Finset.mem_erase.mp h
    have p := period_pos U
    have q : period U ≠ 1 := mt only_first.mp v
    by_cases z : 3 ≤ period U
    · exact ite_eq_left z
    rw [signal,ite_eq_right z,bulb_channel (by omega : period U = 2) y]
  rw [← Finset.add_sum_erase _ _ d,e,Finset.sum_erase_eq_sub d,channel_zero,
    show signal n first = 0 by simp [signal,first_period],cardioid_channel,
    families_card (n+2),mean]
  push_cast
  rw [show (16:ℂ)^n = 2^n*8^n by rw [← mul_pow]; norm_num]
  field_simp
  ring

public lemma mass_eq (n : ℕ) :
    ((families (n+3)).card:ℝ) * mean n ^ 2 = mass n := by
  rw [families_card (n+2),mass,mean]
  push_cast
  rw [div_pow,mul_pow,← pow_mul,mul_comm n 2, pow_mul,
    show ((16:ℝ)^2)^n = 2^n*128^n by rw [← mul_pow]; norm_num]
  field_simp
  ring

public theorem decompose (n : ℕ) : density n = mass n + variation n := by
  have e := congrArg Complex.re (signals n)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,mul_zero,sub_zero] at e
  have t (x : ℂ) : ‖x - (mean n:ℂ)‖^2 = ‖x‖^2 + mean n ^ 2 - 2*x.re * mean n := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [density,variation,t,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,e,← mass_eq]
  ring

public theorem masses : HasSum mass (4001/(8*127^3)) := by
  have h : ‖(1/128:ℝ)‖ < 1 := by norm_num
  have a := hasSum_sq_mul_geometric_of_norm_lt_one h
  have b := hasSum_coe_mul_geometric_of_norm_lt_one h
  have c := hasSum_geometric_of_norm_lt_one h
  convert (((a.sub (b.mul_left 2)).add c).mul_left (1/4096)) using 1
  · funext n
    simp only [mass,one_div,inv_pow]
    ring
  · norm_num

end Tip

end
end MandelbrotArea.Periods.RadialSum
