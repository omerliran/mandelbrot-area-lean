module

public import MandelbrotArea.RadialSumPairMethod
public import MandelbrotArea.PowerExact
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
# The leading multiplier square at infinity, uniformly over periodic points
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

public abbrev Fiber (p : ℕ) := {o : ℂ × ℂ // o.2 ∈ Susceptibility.fixed o.1 p}
public abbrev arg (o : Fiber p) := o.val.1
public abbrev base (o : Fiber p) := o.val.2

@[expose] public def horizon (p : ℕ) : Filter (Fiber p) :=
  comap arg (cobounded ℂ)

public lemma escape_bound (s : IsPeriodicPt (quad c) p z) (t : 0 < p) (b : 2 ≤ ‖c‖) :
    ‖z‖^2 ≤ 2*‖c‖ := by
  by_contra! h
  have l : 2 < ‖z‖ := by nlinarith [norm_nonneg z]
  have v (n : ℕ) (d : ‖z‖ ≤ ‖Periods.point c z n‖) : ‖z‖ < ‖Periods.point c z (n+1)‖ := by
    have i := norm_sub_norm_le (Periods.point c z n ^ 2) (-c)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at i
    rw [point_step,quad]
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) d 2]
  have y (n : ℕ) : ‖z‖ ≤ ‖Periods.point c z n‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (v n ih).le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  exact (v n (y n)).ne (congrArg norm s.eq.symm)

public lemma norm_sq_zero {I : Type} {l : Filter I} {u : I → ℂ}
    (t : Tendsto (fun i ↦ ‖u i‖^2) l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using t.sqrt

public lemma small (t : 0 < p) (i : ℕ) :
    Tendsto (fun o : Fiber p ↦ Periods.point (arg o) (base o) i / arg o) (horizon p) (𝓝 0) := by
  have v : Tendsto (fun o : Fiber p ↦ arg o) (horizon p) (cobounded ℂ) := tendsto_comap
  have b := ((tendsto_inv₀_cobounded.comp v).norm).const_mul 2
  rw [norm_zero,mul_zero] at b
  refine norm_sq_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds b (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_)
  filter_upwards [(tendsto_norm_cobounded_atTop.comp v).eventually (eventually_ge_atTop 2)]
    with o h
  change 2 ≤ ‖arg o‖ at h
  have s : IsPeriodicPt (quad (arg o)) p (base o) := (fixed_iff t).mp o.property
  have d : 0 < ‖arg o‖ := by linarith
  have w : ‖Periods.point (arg o) (base o) i‖^2 ≤ 2*‖arg o‖ := escape_bound (s.apply_iterate i) t h
  simp only [comp_apply,norm_div,norm_inv,div_pow]
  field_simp
  rwa [mul_comm]

public theorem square (t : 0 < p) (i : ℕ) :
    Tendsto (fun o : Fiber p ↦ Periods.point (arg o) (base o) i ^ 2 / arg o)
      (horizon p) (𝓝 (-1)) := by
  have v : Tendsto (fun o : Fiber p ↦ arg o) (horizon p) (cobounded ℂ) := tendsto_comap
  have b := (small t (i+1)).sub_const 1
  rw [zero_sub] at b
  refine b.congr' ?_
  filter_upwards [v.eventually (Susceptibility.far 0)] with o h
  rw [point_step,quad,add_div,div_self h,add_sub_cancel_right]

public theorem multiplier (t : 0 < p) (i : ℕ) :
    Tendsto (fun o : Fiber p ↦ mulAt (arg o) (base o) i ^ 2 / arg o ^ i)
      (horizon p) (𝓝 ((-4:ℂ)^i)) := by
  induction i with
  | zero => simp [mulAt,orbit,tendsto_const_nhds]
  | succ i ih =>
    have h := ((square t i).const_mul 4).mul ih
    rw [mul_neg_one,← pow_succ'] at h
    exact h.congr (fun o ↦ by rw [mulAt_step,pow_succ' (arg o)]; ring)

@[expose] public def scaled (m k : ℕ) (o : Fiber p) :=
  arg o ^ m * (mulAt (arg o) (base o) p)⁻¹ ^ k

public theorem even (t : 0 < p) (d : ℕ) :
    Tendsto (scaled (p*d) (2*d)) (horizon p) (𝓝 (((-4:ℂ)^p)⁻¹ ^ d)) := by
  have v := (multiplier t p).inv₀ (by norm_num)
  refine (v.pow d).congr ?_
  intro o
  rw [inv_div,div_pow]
  simp only [scaled,pow_mul,div_eq_mul_inv,inv_pow]

public theorem decay (t : 0 < p) (b : 2*m < p*k) :
    Tendsto (scaled m k) (horizon p) (𝓝 0) := by
  have v : Tendsto (fun o : Fiber p ↦ arg o) (horizon p) (cobounded ℂ) := tendsto_comap
  have h := ((multiplier t p).inv₀ (by norm_num)).pow k
  have e := h.mul ((tendsto_inv₀_cobounded.comp v).pow (p*k-2*m))
  rw [zero_pow (by omega : p*k-2*m ≠ 0),mul_zero] at e
  have y : Tendsto (fun o : Fiber p ↦ (scaled m k o)^2) (horizon p) (𝓝 0) := by
    refine e.congr' ?_
    filter_upwards [v.eventually (Susceptibility.far 0)] with o z
    simp only [scaled,comp_apply,inv_div,div_pow,← pow_mul,inv_pow,mul_pow]
    rw [pow_sub₀ _ z b.le,mul_comm m 2,mul_comm k 2]
    field_simp
  apply norm_sq_zero
  simpa only [norm_pow,norm_zero] using y.norm

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
