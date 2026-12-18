module

public import MandelbrotArea.RadialSumBandBinomial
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
# One summable majorant for every scaled inverse order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Band

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public lemma small_bound (t : Window q r) (e : 405/2 * Forward.relative 11 q ≤ 1) :
    ‖normalized q r‖ ≤ 2 * (16^r / (r.factorial:ℝ)) := by
  have b := D_pos q r
  refine ((norm_le_norm_sub_add _ (factor q r:ℂ)).trans
    (add_le_add (normalized_error t) (factor_bound t))).trans ?_
  rw [two_mul]
  refine add_le_add_left ?_ _
  refine (mul_le_mul (mul_le_of_le_one_left (by positivity) e) (D_bound t)
    (by positivity) (by positivity)).trans_eq ?_
  rw [←mul_div_assoc,←mul_pow]
  norm_num

public lemma gross (t : q.Prime) (r : ℕ) :
    ‖normalized q r‖ ≤ 52 * (q:ℝ)^5 * (↑(q+r):ℝ)^8 * 256^(q+r) / (q:ℝ)^r := by
  have a : 1 ≤ Forward.choose q := by
    unfold Forward.choose
    exact_mod_cast (Nat.choose_pos (show q-1 ≤ q+2*(q-1)+1 by omega))
  rw [normalized,norm_div,norm_div,norm_mul,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_real,
    Complex.norm_real,Complex.norm_ofNat,Complex.norm_natCast,Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (choose_pos _).le]
  refine div_le_div_of_nonneg_right ((div_le_self (by positivity) a).trans ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (Inner.test_bound t _) (by positivity)).trans_eq ?_
  field_simp
  ring

@[expose] public def base : ℝ := 16^13*256^5

public lemma large_bound (t : q.Prime) (e : q ≤ 4*r) :
    ‖normalized q r‖ ≤ 52 * (base / (q:ℝ))^r := by
  have h := t.pos
  have u : 0 < r := by omega
  have a : 5*r ≤ (16:ℕ)^r := by
    have y : 5 ≤ 8^r := le_trans (by decide : 5 ≤ 8) (le_self_pow₀ (by decide) u.ne')
    rw [show 16 = 8*2 by decide,mul_pow]
    exact Nat.mul_le_mul y (Nat.lt_two_pow_self.le)
  have b : (q:ℝ) ≤ 16^r := by exact_mod_cast (show q ≤ 16^r by omega)
  have y : (↑(q+r):ℝ) ≤ 16^r := by exact_mod_cast (show q+r ≤ 16^r by omega)
  refine (gross t _).trans ?_
  rw [base,div_pow,← mul_div_assoc,mul_pow,pow_right_comm (16:ℝ),← pow_mul (256:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ 52*((16:ℝ)^r)^5*(16^r)^8*256^(5*r) := by gcongr <;> first | omega | norm_num
    _ = _ := by ring

public lemma large_event (z : ℂ) :
    ∀ᶠ q : ℕ in atTop, (base / (q:ℝ))*‖z‖ ≤ 1/2 := by
  have u : Tendsto (fun q : ℕ ↦ (q:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (u.const_mul base).mul_const ‖z‖
  rw [mul_zero,zero_mul] at h
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with q e
  rw [div_eq_mul_inv]
  exact e.le

public lemma small_event :
    ∀ᶠ q : ℕ in atTop, 405/2 * Forward.relative 11 q ≤ 1 := by
  have a := (relative_tendsto 11).const_mul (405/2)
  rw [mul_zero] at a
  exact (a.eventually_lt_const zero_lt_one).mono fun _ e ↦ e.le

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
