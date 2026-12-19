module

public import MandelbrotArea.RadialSumCandidateOddCover
public import MandelbrotArea.RadialSumCandidateOdd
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
# Exact integer denominators for every contact-order deletion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine

/-- Multiplier on the denominator when the new prime factor is `p`. -/
@[expose] public def step (p d : ℕ) :=
  if p ∣ d then p^3 else p^3 + p^2 + p + 1

/-- At most `d` prime extraction steps suffice at input `d`. -/
@[expose] public def cost : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,d =>
    if 1 < d then
      let p := d.minFac
      let k := d/p
      cost n k * step p k
    else 1

public theorem cost_formula (h : 0 < d) (hd : d ≤ n) :
    kernelMass d = kernelMass 1/(cost n d:ℝ) ∧ d^3 ≤ cost n d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    by_cases s : 1 < d
    · let p := d.minFac
      let k := d/p
      have hp : p.Prime := Nat.minFac_prime s.ne'
      have e : p*k=d := Nat.mul_div_cancel' d.minFac_dvd
      have g : 0 < k := Nat.div_pos (Nat.minFac_le h) hp.pos
      have j : k < d := Nat.div_lt_self h hp.one_lt
      obtain ⟨a,b⟩ := ih g (by omega)
      have r : cost (n+1) d = cost n k * step p k := by rw [cost,ite_eq_left s]
      rw [r]
      constructor
      · conv_lhs => rw [← e,mass_mult hp,a]
        rw [Nat.cast_mul,div_mul_eq_div_div,step]
        split <;> simp
      · have t : p^3 ≤ step p k := by unfold step; split <;> omega
        conv_lhs => rw [← e,mul_pow,mul_comm]
        exact Nat.mul_le_mul b t
    · have e : d=1 := by omega
      simp [e,cost]

@[expose] public def price (d : ℕ) := cost d d

public theorem finite_filter (hd : 1 < d) :
    HasSum (turn d) (Affine.factor - (apery/fourth)/(price d:ℝ)) := by
  have e := excluded_total hd
  rwa [excluded,(cost_formula (zero_lt_one.trans hd) le_rfl).1,mass_one] at e

@[expose] public def gap (k n : ℕ) : Prop :=
  k*109461680*n+348913616427 < 34754351067*n ∧
  34754351068*n < (k+1)*109460719*n+348913616426

public instance (k n : ℕ) : Decidable (gap k n) := by unfold gap; infer_instance

private def test (d : ℕ) :=
  let n := price d
  (34754351067*n-348913616427)/(109461680*n)

public theorem gap_all (h : 2 < d) : ∃ k, gap k (price d) := by
  by_cases e : d < 19
  · have u : ∀ z : Fin 19, 2 < z.val → gap (test z.val) (price z.val) := by decide +kernel
    exact ⟨test d,u ⟨d,e⟩ h⟩
  · have c : 19^3 ≤ price d :=
      (Nat.pow_le_pow_left (le_of_not_gt e) 3).trans
        (cost_formula (by omega : 0 < d) le_rfl).2
    exact ⟨317,by unfold gap; constructor <;> omega⟩

public theorem all_price :
    3.48913616426 < π*(apery/fourth) ∧ π*(apery/fourth) < 3.48913616427 := by
  have d := discount
  have a : apery/fourth = 2-(2*fourth-apery)/fourth := by
    have t := Affine.positive
    field_simp
    ring
  have b : 1.110626535326 < apery/fourth := by linarith
  have c : apery/fourth < 1.110626535327 := by linarith
  constructor
  · refine lt_of_lt_of_le (b:=3.14159265358979323846*1.110626535326) (by norm_num) ?_
    exact mul_le_mul Real.pi_gt_d20.le b.le (by norm_num) Real.pi_pos.le
  · refine lt_of_le_of_lt (b:=3.14159265358979323847*1.110626535327) ?_ (by norm_num)
    exact mul_le_mul Real.pi_lt_d20.le c.le (by linarith) (by norm_num)

public theorem nontrivial_price :
    0.34754351067 < π*Affine.factor ∧ π*Affine.factor < 0.34754351068 := by
  have e : Affine.factor = apery/fourth-1 := by
    have v := Affine.positive
    unfold Affine.factor
    field_simp
  have b : 1.110626535326 < apery/fourth ∧ apery/fourth < 1.110626535327 := by
    have t : apery/fourth = 2-(2*fourth-apery)/fourth := by
      have v := Affine.positive
      field_simp
      ring
    constructor <;> linarith [discount.1,discount.2]
  rw [e]
  constructor
  · refine lt_of_lt_of_le (b:=3.14159265358979323846*0.110626535326) (by norm_num) ?_
    exact mul_le_mul Real.pi_gt_d20.le (by linarith [b.1]) (by norm_num) Real.pi_pos.le
  · refine lt_of_le_of_lt (b:=3.14159265358979323847*0.110626535327) ?_ (by norm_num)
    exact mul_le_mul Real.pi_lt_d20.le (by linarith [b.2]) (by linarith [b.1]) (by norm_num)

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
