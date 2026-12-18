module

public import MandelbrotArea.RadialSumCompareMass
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
# A relative estimate for the full Cauchy transform
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma gap_bound (t : Ready q) (e : ‖b‖ ≤ domain q) (r : ℕ) :
    ‖Hyper.gap q r * b^r‖ ≤ drop (2*width q) q * piece q b r + tail q r := by
  rcases le_total r (width q * q) with y|y
  · refine le_add_of_le_of_nonneg ?_ (tail_nonneg _ _)
    rw [norm_mul,norm_pow,piece,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (coefficient_bound (frame t y) (near t y)) (by positivity)
  have a := (Nat.le_mul_of_pos_left q (width_pos t.pos)).trans y
  refine le_add_of_nonneg_of_le (mul_nonneg (drop_nonneg _ _) (piece_nonneg t.pos b r)) ?_
  rw [tail,ite_eq_left a,bill,Hyper.gap,sub_mul]
  exact (norm_sub_le _ _).trans ((add_le_add (actual_bound t y e)
    (target_bound t y e)).trans_eq (by ring))

public lemma difference (t : Ready q) (e : ‖b‖ ≤ domain q) :
    ‖Inner.core q b - (Rotation.weight q:ℂ)*Hyper.model q b‖ ≤
      drop (2*width q) q * mass q b + ∑' r, tail q r := by
  have y := (mass_sum t.pos (radius_bound t.pos e)).mul_left (drop (2*width q) q)
  have a := gap_sum t.prime e
  rw [← a.tsum_eq]
  refine (norm_tsum_le_tsum_norm a.summable.norm).trans
    ((a.summable.norm.tsum_le_tsum (gap_bound t e) (y.add (tail_sum q))).trans_eq ?_)
  rw [y.tsum_add (tail_sum q),tsum_mul_left,mass]

@[expose] public def quality (q : ℕ) (b : ℂ) :=
  (Inner.core q b - (Rotation.weight q:ℂ)*Hyper.model q b) /
    Hyper.model q (‖b‖:ℂ)

public theorem estimate (t : Ready q) (e : ‖b‖ ≤ domain q) :
    ‖quality q b‖ ≤ drop (2*width q) q + ∑' r, tail q r := by
  have h := radius_bound t.pos e
  have a := mass_one t.pos h
  have y : 0 ≤ ∑' r, tail q r := tsum_nonneg (tail_nonneg q)
  rw [quality,norm_div,mass_norm t.pos h,div_le_iff₀ (zero_lt_one.trans_le a),add_mul]
  exact (difference t e).trans (add_le_add le_rfl (le_mul_of_one_le_right y a))

public theorem relative {z : ℕ → ℂ}
    (e : ∀ᶠ n in atTop, ‖z n‖ ≤ domain (Deform.prime n)) :
    Tendsto (fun n ↦ quality (Deform.prime n) (z n)) atTop (𝓝 0) := by
  have a := (widening.add tail_limit).comp prime_tendsto
  rw [zero_add] at a
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ a)
  filter_upwards [e,ready] with n h t
  exact estimate t h

public theorem removable {f : ℕ → ℝ}
    (e : ∀ᶠ n in atTop, f n ∈ Icc 0 (domain (Deform.prime n))) :
    Tendsto (fun n ↦ Inner.core (Deform.prime n) (f n) /
      Hyper.model (Deform.prime n) (f n)) atTop (𝓝 1) := by
  have h : ∀ᶠ n in atTop, ‖(f n:ℂ)‖ ≤ domain (Deform.prime n) := by
    filter_upwards [e] with n y
    rw [Complex.norm_real,Real.norm_of_nonneg y.1]
    exact y.2
  have y := (relative (z:=fun n ↦ (f n:ℂ)) h).add Deform.weight_limit
  rw [zero_add] at y
  refine y.congr' ?_
  filter_upwards [e,h] with n a b
  have l := radius_bound (is_prime n).pos b
  have d := mass_norm (is_prime n).pos l
  have c := mass_one (is_prime n).pos l
  rw [Complex.norm_real,Real.norm_of_nonneg a.1] at d
  have i : Hyper.model (Deform.prime n) (f n) ≠ 0 :=
    norm_ne_zero_iff.mp (d.trans_ne (zero_lt_one.trans_le c).ne')
  rw [quality,Complex.norm_real,Real.norm_of_nonneg a.1,sub_div,
    mul_div_cancel_right₀ _ i,sub_add_cancel]

public theorem transform_limit {f : ℕ → ℝ}
    (e : ∀ᶠ n in atTop, f n ∈ Ioc 0 (domain (Deform.prime n))) :
    Tendsto (fun n ↦ Inner.normalized (Deform.prime n) (f n) /
      Hyper.model (Deform.prime n) (f n)) atTop (𝓝 1) := by
  refine (removable (f:=f) (e.mono (fun _ a ↦ Ioc_subset_Icc_self a))).congr' ?_
  filter_upwards [e] with n t
  have h : ‖(f n:ℂ)‖ ≤ domain (Deform.prime n) := by
    rw [Complex.norm_real,Real.norm_of_nonneg t.1.le];exact t.2
  have i := Disk.transform_eq (is_prime n) (inside (is_prime n).pos h)
  have a : (Forward.choose (Deform.prime n):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (choose_pos _).ne'
  have u := Complex.ofReal_ne_zero.mpr t.1.ne'
  rw [Inner.core,Inner.normalized,neg_mul,neg_mul,←mul_neg,i]
  field_simp

public theorem fixed_limit (y : 0 < x) (e : x < 1/16) :
    Tendsto (fun n ↦ Inner.normalized (Deform.prime n) (x:ℂ) /
      Hyper.model (Deform.prime n) (x:ℂ)) atTop (𝓝 1) :=
  transform_limit (f:=fun _ ↦ x)
    ((prime_tendsto.eventually (domain_limit.eventually_const_lt e)).mono
      (fun _ h ↦ ⟨y,h.le⟩))

public lemma domain_pos (t : 0 < q) : 0 < domain q :=
  div_pos (Real.exp_pos _) (Disk.rate_pos t)

public theorem approaching :
    Tendsto (fun n ↦ Inner.normalized (Deform.prime n) (domain (Deform.prime n)) /
      Hyper.model (Deform.prime n) (domain (Deform.prime n))) atTop (𝓝 1) :=
  transform_limit (f:=fun n ↦ domain (Deform.prime n))
    (Eventually.of_forall (fun n ↦ ⟨domain_pos (is_prime n).pos,le_rfl⟩))

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
