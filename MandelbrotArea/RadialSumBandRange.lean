module

public import MandelbrotArea.RadialSumTransferWalk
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
# Inverse orders in a fixed proportion of the first transfer band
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

@[expose] public def Window (q r : ℕ) := q.Prime ∧ 5 ≤ q ∧ 4*r ≤ q

public lemma Window.prime (t : Window q r) : q.Prime := t.1
public lemma Window.pos (t : Window q r) : 0 < q := t.1.pos
public lemma Window.less (t : Window q r) : q+r < 2*q := by
  obtain ⟨_,h,l⟩ := t
  omega

public lemma power_growth (u : 5 ≤ q) : 4*q < 2^q := by
  induction q,u using Nat.le_induction with
  | base => decide
  | succ q u ih =>
    rw [pow_succ]
    omega

public lemma Window.growth (t : Window q r) : 3*(q+r) < 2^q := by
  have y := power_growth t.2.1
  have b := t.2.2
  omega

public lemma Window.geometric (t : Window q r) : (2:ℝ)^r ≤ (4/3:ℝ)^q := by
  have y := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ (4/3:ℝ)^4) r
  rw [←pow_mul] at y
  exact y.trans (pow_le_pow_right₀ (by norm_num) t.2.2)

public lemma Window.prefix (t : Window q r) : (2:ℝ)^r ≤ (3/2:ℝ)^q :=
  t.geometric.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) q)

@[expose] public def D (q r : ℕ) := (Transfer.binom q (q+r):ℝ)
@[expose] public def A (q r : ℕ) := ((q+2*(q+r-1)+1).choose (q+r-1):ℝ)
@[expose] public def loss (q r : ℕ) := (3/2:ℝ)^q * 2^r * D q r
@[expose] public def main (q r : ℕ) := (2:ℝ)^q * D q r

public lemma D_eq (q r : ℕ) : D q r = ((q+r-1+r).choose r:ℝ) := by
  rw [D,Transfer.binom,Nat.add_sub_cancel_left]

public lemma D_pos (q r : ℕ) : 0 < D q r := by
  rw [D_eq]
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

public lemma A_pos (q r : ℕ) : 0 < A q r :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

public lemma loss_pos (q r : ℕ) : 0 < loss q r := by
  have := D_pos q r
  unfold loss
  positivity

public lemma main_pos (q r : ℕ) : 0 < main q r := by
  have := D_pos q r
  unfold main
  positivity

public lemma loss_main (t : Window q r) : loss q r ≤ main q r := by
  rw [loss,main]
  refine mul_le_mul_of_nonneg_right ?_ (D_pos _ _).le
  refine (mul_le_mul_of_nonneg_left t.geometric (by positivity : 0 ≤ (3/2:ℝ)^q)).trans_eq ?_
  rw [←mul_pow]
  norm_num

public lemma main_coarse (q r : ℕ) : main q r ≤ 4^(q+r) := by
  have y : D q r ≤ 2^(q+r-1+r) := by rw [D_eq];exact_mod_cast Nat.choose_le_two_pow _ _
  rw [main]
  refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (2:ℝ)^q)).trans ?_
  rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
