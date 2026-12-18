module

public import MandelbrotArea.RadialSumHyperTerm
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
# A summable error on fixed disks for the entire near band
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Hyper

open Susceptibility Rotation Forward Transfer Deform Band
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public lemma D_weight (q r : ℕ) :
    D q r ≤ (49/48:ℝ)^q * (49^2/48)^r := by
  have y : D q r ≤ ((q+2*r).choose r:ℝ) := by
    rw [D_eq]
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  have a := Finset.single_le_sum (s:=Finset.range (q+2*r+1))
    (f:=fun i ↦ (1:ℝ)^i * 48^(q+2*r-i) * ((q+2*r).choose i:ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : r<q+2*r+1))
  rw [←add_pow,one_pow,one_mul,show q+2*r-r=q+r by omega,show (1:ℝ)+48=49 by norm_num,mul_comm] at a
  refine y.trans ((le_div_iff₀ (by positivity : 0 < (48:ℝ)^(q+r))).mpr a |>.trans_eq ?_)
  rw [div_pow,div_pow,pow_add,pow_mul,pow_add]
  ring

@[expose] public def relative (q : ℕ) := (q:ℝ)^11 * (49/8:ℝ)^q / Forward.choose q
@[expose] public def size (q : ℕ) := 405/2 * relative q

public theorem relative_limit : Tendsto relative atTop (𝓝 0) := by
  have y := (tendsto_pow_const_mul_const_pow_of_lt_one 11 (by norm_num : (0:ℝ) ≤ 49/50)
    (by norm_num)).mul_const ((25/4:ℝ)^10 / Forward.choose 10)
  rw [zero_mul] at y
  refine squeeze_zero' (Eventually.of_forall fun q ↦ div_nonneg (by positivity)
    (choose_pos _).le) ?_ y
  filter_upwards [eventually_ge_atTop 10] with q t
  have h := choose_pos q
  have e := choose_pos 10
  rw [relative,show (49/50:ℝ)=(49/8)/(25/4) by norm_num,div_pow (49/8:ℝ) (25/4) q]
  field_simp
  linarith only [power_bound t]

public theorem size_limit : Tendsto size atTop (𝓝 0) := by
  unfold size
  simpa only [mul_zero] using relative_limit.const_mul (405/2)

public lemma size_nonneg (q : ℕ) : 0 ≤ size q := by
  have := choose_pos q
  unfold size relative
  positivity

public lemma near_bound (t : Window q r) (l : ‖b‖ ≤ 1/1024) :
    ‖gap q r * b^r‖ ≤ size q * (1/2:ℝ)^r := by
  have a := choose_pos q
  have y : 0 ≤ Forward.relative 11 q := by unfold Forward.relative; positivity
  have := D_pos q r
  rw [norm_mul,norm_pow]
  refine (mul_le_mul ((gap_bound t).trans
    (mul_le_mul_of_nonneg_left (D_weight q r) (by positivity)))
    (pow_le_pow_left₀ (norm_nonneg _) l r) (by positivity) (by positivity)).trans ?_
  calc
    _ = size q * (8*(49^2/48)/1024)^r := by
      rw [size,relative,Forward.relative,show (49/8:ℝ)=6*(49/48) by norm_num,
        mul_pow,show (8*(49^2/48)/1024:ℝ) = 8*(49^2/48)*(1/1024) by ring,
        mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (by norm_num) r) (size_nonneg q)

end TracePair.Hyper

end
end MandelbrotArea.Periods.RadialSum
