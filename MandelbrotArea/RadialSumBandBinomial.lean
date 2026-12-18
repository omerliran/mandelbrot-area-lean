module

public import MandelbrotArea.RadialSumBandRatio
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
# Scaling the binomial by the prime and taking fixed offsets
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

public theorem D_scaled (t : 0 < q) (r : ℕ) :
    D q r / (q:ℝ)^r =
      (∏ i ∈ Finset.range r, ((q:ℝ)+((r:ℝ)+i))/q) / r.factorial := by
  have z : (q+r).ascFactorial r = r.factorial * (q+r-1+r).choose r := by
    simpa only [Nat.sub_add_cancel (Nat.add_pos_left t r)] using
      Nat.ascFactorial_eq_factorial_mul_choose (q+r-1) r
  rw [D_eq,Finset.prod_div_distrib,Finset.prod_const,Finset.card_range]
  have l : ∏ i ∈ Finset.range r, ((q:ℝ)+((r:ℝ)+i)) = ((q+r).ascFactorial r:ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by push_cast;ring
  rw [l,z,Nat.cast_mul]
  field_simp

public lemma D_bound (t : Window q r) : D q r / (q:ℝ)^r ≤ 2^r / r.factorial := by
  have h := t.2.2
  have a : 0 < (q:ℝ) := by exact_mod_cast t.pos
  rw [D_scaled t.pos]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have l (i : ℕ) (e : i ∈ Finset.range r) : ((q:ℝ)+(r+i:ℝ))/q ≤ 2 := by
    rw [div_le_iff₀ a]
    rw [Finset.mem_range] at e
    exact_mod_cast (show q+(r+i) ≤ 2*q by omega)
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) l).trans_eq ?_
  rw [Finset.prod_const,Finset.card_range]

public theorem D_limit (r : ℕ) :
    Tendsto (fun q : ℕ ↦ D q r / (q:ℝ)^r) atTop (𝓝 (1/r.factorial)) := by
  have u (i : ℕ) (_ : i ∈ Finset.range r) := linear_limit 1 (r+i)
  have y := (tendsto_finsetProd _ u).div_const (r.factorial:ℝ)
  simp only [Finset.prod_const_one,one_mul] at y
  refine y.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q t
  exact (D_scaled t r).symm

public lemma ratio_1 (r : ℕ) :
    Tendsto (fun q : ℕ ↦ (q:ℝ)/(q+r)) atTop (𝓝 1) := by
  simpa only [one_mul,inv_div,inv_one] using (linear_limit 1 r).inv₀ one_ne_zero

public theorem factor_limit (r : ℕ) :
    Tendsto (fun n ↦ factor (Deform.prime n) r) atTop (𝓝 ((9/2)^r/r.factorial)) := by
  have a : Tendsto (fun n ↦ Rotation.weight (Deform.prime n)) atTop (𝓝 1) := by
    simpa only [comp_def,Complex.ofReal_re,Complex.one_re] using
      Complex.continuous_re.continuousAt.tendsto.comp Deform.weight_limit
  have h := (((ratio_1 r).comp prime_tendsto).mul a).mul ((A_limit r).comp prime_tendsto)
  simpa only [factor,comp_def,one_mul,one_div,←div_eq_mul_inv] using h.mul ((D_limit r).comp prime_tendsto)

public theorem factor_bound (t : Window q r) :
    ‖(factor q r:ℂ)‖ ≤ 16^r / (r.factorial:ℝ) := by
  have a := choose_pos q
  have b := D_pos q r
  have e := A_pos q r
  have l := t.pos
  have y : (q:ℝ)/(q+r) * Rotation.weight q ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) (Rotation.weight_bound _)).trans
      ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity)))
  rw [factor,Complex.norm_real,Real.norm_of_nonneg (by have := Rotation.weight_pos q; positivity)]
  refine (mul_le_mul ((mul_le_of_le_one_left (by positivity) y).trans (A_bound l r))
    (D_bound t) (by positivity) (by positivity)).trans ?_
  rw [←mul_div_assoc,←mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (by positivity)

public lemma event (r : ℕ) : ∀ᶠ q in atTop, 5 ≤ q ∧ 4*r ≤ q :=
  (eventually_ge_atTop 5).and (eventually_ge_atTop (4*r))

public lemma window (r : ℕ) : ∀ᶠ n in atTop, Window (Deform.prime n) r := by
  filter_upwards [prime_tendsto.eventually (event r)] with n e
  exact ⟨is_prime _,e⟩

public theorem coefficient_limit (r : ℕ) :
    Tendsto (fun n ↦ normalized (Deform.prime n) r) atTop
      (𝓝 ((9/2:ℂ)^r / r.factorial)) := by
  have y := ((((relative_tendsto 11).const_mul (405/2)).mul_const (8^r)).mul (D_limit r)).comp
    prime_tendsto
  rw [mul_zero,zero_mul,zero_mul] at y
  have b : Tendsto (fun n ↦ normalized (Deform.prime n) r - (factor (Deform.prime n) r:ℂ))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ y)
    filter_upwards [window r] with _ h
    exact normalized_error h
  have u := b.add (Complex.continuous_ofReal.continuousAt.tendsto.comp (factor_limit r))
  simpa only [comp_def,sub_add_cancel,zero_add,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] using u

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
