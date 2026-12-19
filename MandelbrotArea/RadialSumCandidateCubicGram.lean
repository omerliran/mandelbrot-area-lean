module

public import MandelbrotArea.RadialSumCandidateJacobi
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
# Norms of the two cubic observables over all conjugates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Cubic

open Three Reversion

public theorem roots (l : Label) : base l ^3 + 15*base l = 11 := by
  unfold base
  linear_combination 27 * (mem_roots.mp l.property)

public theorem anchor :
    ∃ t : ℝ, t ∈ Icc 0.70952087299415979773419 0.70952087299415979773420 ∧
      t^3+15*t = 11 := by
  have h : Continuous (fun t : ℝ ↦ t^3+15*t) := by fun_prop
  obtain ⟨t,r,e⟩ := intermediate_value_Icc
    (a := 0.70952087299415979773419) (b := 0.70952087299415979773420) (by norm_num)
    h.continuousOn (show (11:ℝ) ∈ Icc _ _ by norm_num)
  exact ⟨t,r,e⟩

private lemma real_label {t : ℝ} (ht : t^3+15*t=11) : ∃ l : Label, base l = t := by
  have h : (t:ℂ)^3+15*t=11 := by exact_mod_cast ht
  let l : Label := ⟨((t:ℂ)-2)/3,mem_roots.mpr (by linear_combination h / 27)⟩
  exact ⟨l,by change 3*(((t:ℂ)-2)/3)+2 = t; ring⟩

private lemma other {t : ℝ} {u : ℂ} (p : u^2+t*u+(t:ℂ)^2+15=0) :
    conj u = -(t:ℂ)-u := by
  have e := congrArg Complex.re p
  have k := congrArg Complex.im p
  simp [pow_two,Complex.mul_re,Complex.mul_im] at e k
  have nz : u.im ≠ 0 := by
    intro h
    rw [h] at e
    nlinarith [sq_nonneg (2*u.re+t)]
  have a : 2*u.re+t=0 := (mul_eq_zero.mp (show (2*u.re+t)*u.im=0 by linarith)).resolve_right nz
  apply Complex.ext <;> simp
  linarith

private lemma norm_other {t : ℝ} {u : ℂ} (p : u^2+t*u+(t:ℂ)^2+15=0) (b g : ℝ) :
    ‖b*u+g*partner u‖^2 =
      (b-t*g)^2*(t^2+15)+(t^2+5)*(t*b+5*g)*g := by
  have e : partner u = -t*u-(t:ℂ)^2-5 := by
    unfold partner
    linear_combination p
  apply Complex.ofReal_injective
  rw [Complex.sq_norm,← Complex.mul_conj,e]
  push_cast
  simp only [map_add,map_sub,map_mul,map_neg,map_pow,Complex.conj_ofReal,map_ofNat,other p]
  linear_combination -((b:ℂ)-t*g)^2*p

public theorem gram {t : ℝ} (ht : t^3+15*t=11) (b g : ℝ) :
    (∑ l : Label, ‖b*base l+g*partner (base l)‖^2) =
      (30*b^2+150*g^2) + (33*g^2-30*b*g)*t + (3*b^2+15*g^2)*t^2 := by
  obtain ⟨i,z⟩ := real_label ht
  let S := Finset.univ.erase i
  have e : (∑ l ∈ S, ‖b*base l+g*partner (base l)‖^2) =
      2*((b-t*g)^2*(t^2+15)+(t^2+5)*(t*b+5*g)*g) := by
    have c : S.card = 2 := by
      rw [show S = Finset.univ.erase i from rfl,Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ,three_labels]
    rw [← show (S.card:ℝ) = 2 by exact_mod_cast c,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro l h
    have d : base l - (t:ℂ) ≠ 0 := by
      intro m
      have v : base l = base i := (sub_eq_zero.mp m).trans z.symm
      exact (Finset.mem_erase.mp h).1 (Subtype.ext (by unfold base at v; linear_combination v/3))
    apply norm_other
    apply mul_left_cancel₀ d
    have a : (t:ℂ)^3+15*t=11 := by exact_mod_cast ht
    linear_combination roots l - a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),e,z,partner]
  rw [show (b:ℂ)*t+g*((t:ℂ)^2+10) = ((b*t+g*(t^2+10):ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linear_combination 3*t*g^2*ht

end Candidate.Cubic

end
end MandelbrotArea.Periods.RadialSum
