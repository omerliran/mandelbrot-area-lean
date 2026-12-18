module

public import MandelbrotArea.RadialSumLogPostAnalytic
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
# Singling out the fixed point near zero in the periodic trace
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

namespace Post

open Gap

public lemma trace_near (t : 0 < n) (a : c ∉ forbidden n) :
    Susceptibility.trace n c = ∑ w ∈ fixed c n, (mulAt c w n)⁻¹ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  have u := power_formula t one_pos (n:=m) (mul_one _) a
  simp only [powerTrace,pow_one,Nat.succ_eq_add_one,Nat.add_sub_cancel] at u
  rw [u,cauchy_trace (fun d ↦ a (.inr d))]

public lemma fixed_pair (a : z^2+c=z) (d : z ≠ 1-z) :
    fixed c 1 = {z,1-z} := by
  ext w
  rw [fixed_iff one_pos,Finset.mem_insert,Finset.mem_singleton]
  change w^2+c=w ↔ _
  constructor
  · intro h
    have e : (w-z)*(w-(1-z)) = 0 := by linear_combination h-a
    exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp
  rintro (rfl|rfl)
  · exact a
  linear_combination a

public lemma fixed_weight (t : z ∈ fixed c 1) (n : ℕ) :
    (mulAt c z n)⁻¹ = (2*z)⁻¹^n := by
  have y := weight_pow (show point c z 1 = z from (fixed_iff one_pos).mp t) n
  rw [one_mul,mulAt_step] at y
  rw [y]
  change ((2*z*1)^n)⁻¹ = _
  rw [mul_one,inv_pow]

public lemma exact_fixed_pair (h : z^2+c=z) (d : z ≠ 1-z) (n : ℕ) :
    ∑ w ∈ fixed c 1, (mulAt c w n)⁻¹ = (2*z)⁻¹^n+(2*(1-z))⁻¹^n := by
  have u := fixed_pair h d
  have a : z ∈ fixed c 1 := by rw [u]; simp
  have b : 1-z ∈ fixed c 1 := by rw [u]; simp
  rw [u,Finset.sum_insert (by simpa using d),Finset.sum_singleton,
    fixed_weight a,fixed_weight b]

variable (M : Motion n)

@[expose] public def ratioAt (c : ℂ) := (M.move 1 c)⁻¹
@[expose] public def mark (c : ℂ) := c * ratioAt M c

public lemma ratio_analytic : AnalyticAt ℂ (ratioAt M) 0 :=
  (M.analytic 1 (one_phase _ M.pos)).fun_inv (by rw [M.initial _ (one_phase _ M.pos),inv_one]; norm_num)

public lemma ratio_zero : ratioAt M 0 = 1 := by
  rw [ratioAt,M.initial _ (one_phase _ M.pos),inv_one,inv_one]

public theorem marks : ∀ᶠ c in 𝓝 (0:ℂ), (mark M c)^2+c=mark M c ∧
    1-mark M c=M.move 1 c ∧ mark M c ≠ 1-mark M c ∧ M.move 1 c ∈ fixed c 1 := by
  have b := M.analytic _ (one_phase _ M.pos)
  have j : M.move 1 0 = 1 := by rw [M.initial _ (one_phase _ M.pos),inv_one]
  have a := b.continuousAt.eventually_ne (show M.move 1 0 ≠ 0 by rw [j]; norm_num)
  have l := b.continuousAt.eventually_ne (show M.move 1 0 ≠ 1/2 by rw [j]; norm_num)
  filter_upwards [M.one,a,l] with c h y z
  have t : M.move 1 c ^2+c=M.move 1 c := (fixed_iff one_pos).mp h
  have e : mark M c = 1-M.move 1 c := by
    rw [mark,ratioAt]
    field_simp
    linear_combination t
  rw [e,sub_sub_cancel]
  refine ⟨?_,rfl,?_,h⟩
  · linear_combination t
  intro d
  exact z (by linear_combination -d/2)

public theorem corresponds :
    Susceptibility.trace n =ᶠ[𝓝[≠] 0] fun c ↦ M.repelling c + (2*mark M c)⁻¹^n := by
  filter_upwards [M.decomposition,(marks M).filter_mono nhdsWithin_le_nhds,
    eventually_allowed M.pos] with c e a b
  obtain ⟨h,d,u,k⟩ := a
  have t : M.reciprocal 1 c = (2*M.move 1 c)⁻¹^n := fixed_weight k n
  rw [← nonfixed_sum M.pos,Finset.sum_sdiff_eq_sub
    (fixed_inclusion one_pos (one_dvd n) M.pos),exact_fixed_pair h u,d,t] at e
  rw [trace_near M.pos (b _ (dvd_refl _))]
  linear_combination -e

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
