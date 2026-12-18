module

public import MandelbrotArea.RadialSumPairSuppression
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
# Restrictions on adjacent moment quotients at the radius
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

/-- Positive and subgeometric, with every polynomial multiple vanishing. -/
public structure Edge (v : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < v j
  lower : ∀ x : ℝ, 0 < x → x < 1 → ∀ᶠ j : ℕ in atTop, x^j < v j
  upper : ∀ q : ℕ, Tendsto (fun j : ℕ ↦ (j:ℝ)^q * v j) atTop (𝓝 0)

namespace Edge
variable {v : ℕ → ℝ}

public theorem no_geometric (h : Edge v) (p : 0 < x) (l : x < 1) :
    ¬ ∀ᶠ j in atTop, v (j+1) ≤ x * v j := by
  intro g
  obtain ⟨N,s⟩ := eventually_atTop.1 g
  obtain ⟨y,e,b⟩ := exists_between l
  have a : 0 < y := p.trans e
  have d : ∀ j ≥ N, v j ≤ x^j * (v N / x^N) := by
    intro j t
    induction j, t using Nat.le_induction with
    | base => rw [mul_div_cancel₀ _ (pow_ne_zero _ p.ne')]
    | succ j t ih =>
      rw [pow_succ',mul_assoc]
      exact (s j t).trans (mul_le_mul_of_nonneg_left ih p.le)
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p.le a.le)
    ((div_lt_one a).mpr e)).mul_const (v N / x^N)
  rw [zero_mul] at u
  obtain ⟨j,t,m,r⟩ := ((eventually_ge_atTop N).and
    ((h.lower y a b).and (u.eventually_lt_const zero_lt_one))).exists
  rw [div_pow,div_mul_eq_mul_div,div_lt_one (pow_pos a _)] at r
  exact (m.trans_le (d j t)).not_ge r.le

public theorem no_polynomial (h : Edge v) (q : ℕ) :
    ¬ ∀ᶠ j : ℕ in atTop, (j:ℝ)*v j ≤ (j+q:ℝ)*v (j+1) := by
  intro g
  obtain ⟨N,s⟩ := eventually_atTop.1 (g.and (eventually_gt_atTop 0))
  have grow (j : ℕ) (t : N ≤ j) :
      (j:ℝ)^q * v j ≤ ((j+1:ℕ):ℝ)^q * v (j+1) := by
    have p : 0 < (j:ℝ) := by exact_mod_cast (s j t).2
    have b := one_add_mul_le_pow (a:=(j:ℝ)⁻¹) (by linarith [inv_pos.mpr p]) q
    have d : v j ≤ (1+(q:ℝ)*(j:ℝ)⁻¹) * v (j+1) := by
      field_simp
      nlinarith only [(s j t).1]
    have u := d.trans (mul_le_mul_of_nonneg_right b (h.pos _).le)
    refine (mul_le_mul_of_nonneg_left u (pow_pos p q).le).trans_eq ?_
    rw [← mul_assoc,← mul_pow,mul_add,mul_one,mul_inv_cancel₀ p.ne',Nat.cast_add,Nat.cast_one]
  have d : ∀ j ≥ N, (N:ℝ)^q * v N ≤ (j:ℝ)^q * v j := by
    intro j t
    induction j, t using Nat.le_induction with
    | base => exact le_rfl
    | succ j t ih => exact ih.trans (grow j t)
  have p : 0 < (N:ℝ)^q*v N :=
    mul_pos (pow_pos (by exact_mod_cast (s N le_rfl).2) _) (h.pos _)
  obtain ⟨j,t,b⟩ := ((eventually_ge_atTop N).and ((h.upper q).eventually_lt_const p)).exists
  exact b.not_ge (d j t)

end Edge

public theorem diagonal_edge :
    Edge (fun j ↦ (diagonal j:ℝ)/exponent^j) where
  pos j := div_pos (diagonal_pos j) (pow_pos exponent_pos _)
  lower x t h := by
    have p : x*exponent < exponent := mul_lt_of_lt_one_left exponent_pos h
    filter_upwards [overtakes (mul_pos t exponent_pos).le p] with j d
    rw [lt_div_iff₀ (pow_pos exponent_pos _)]
    rwa [mul_pow] at d
  upper q := (diagonal_summable q).tendsto_atTop_zero

public theorem full_edge : Edge normalized where
  pos := normalized_pos
  lower x t h := (diagonal_edge.lower x t h).mono fun j d ↦ d.trans_le
    (div_le_div_of_nonneg_right (average_le j j) (pow_pos exponent_pos _).le)
  upper := rapid

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
