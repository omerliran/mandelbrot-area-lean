module

public import MandelbrotArea.RadialSumCandidateOrbitMass
public import MandelbrotArea.RadialSumCandidateOrbitFive
public import MandelbrotArea.RadialSumCandidateFourTest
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
import Mathlib.Tactic.FinCases

/-!
# The nonlinear correction changes sign at period five
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Orbit

namespace Five

private def C : Fin 4 → ℂ := ![c0,c1,conj c0,conj c1]

private def D : Fin 4 → ℝ := ![25.78008,42.22626,25.78008,42.22626]

private lemma all (i : Fin 4) : Certified (C i) 0.0000001 4 (D i) := by
  fin_cases i
  · exact root0
  · exact root1
  · exact root0.conjugate
  · exact root1.conjugate

private lemma apart (i j : Fin 4) (d : i ≠ j) : 2*0.0000001 < dist (C i) (C j) := by
  by_contra! k
  have h := pow_le_pow_left₀ dist_nonneg k 2
  rw [dist_eq_norm,Complex.sq_norm] at h
  fin_cases i <;> fin_cases j <;> first | exact d rfl |
    norm_num [C,c0,c1,Complex.normSq_apply] at h

public theorem area : 0.00413094*π ≤ Periods.area 5 := by
  have q (i : Fin 4) : 0 < D i := by fin_cases i <;> norm_num [D]
  refine le_trans ?_ (lower C D all q apart)
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  rw [Fin.sum_univ_four]
  norm_num [D]

public theorem positive : 0.00041136 < Affine.balance 5 := by
  rw [Affine.balance,Affine.prime_correction (by decide : Nat.Prime 5)]
  push_cast
  linarith [area,Real.pi_gt_d20]

public theorem changes : Affine.balance 4 < 0 ∧ 0 < Affine.balance 5 := by
  constructor <;> linarith [Four.negative,positive]

public theorem no_scale (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (c : ℝ) :
    ¬∀ n, Affine.balance n = c*p n := by
  intro h
  rcases le_total 0 c with a|a
  · exact changes.1.not_ge ((mul_nonneg a (hp 4)).trans_eq (h 4).symm)
  · exact changes.2.not_ge ((h 5).trans_le (mul_nonpos_of_nonpos_of_nonneg a (hp 5)))

public theorem beats_all (d m : ℕ) : Parity.profile d m 5 < Affine.balance 5 := by
  apply lt_of_le_of_lt _ changes.2
  unfold Parity.profile
  split
  · exact mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
      (by positivity)
  · exact le_rfl

end Five

/-- Already among the odd prime periods, no real multiple of any
nonnegative weight can reproduce the actual period balances. -/
public theorem odd_primes (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (c : ℝ) :
    ¬∀ n : ℕ, n.Prime → Odd n → Affine.balance n = c*p n := by
  intro h
  rcases le_total 0 c with a|a
  · have v := (mul_nonneg a (hp 3)).trans_eq
      (h 3 Nat.prime_three ⟨1,by decide⟩).symm
    linarith [Cubic.defect.2]
  · exact Five.changes.2.not_ge
      ((h 5 (by decide) ⟨2,by decide⟩).trans_le (mul_nonpos_of_nonpos_of_nonneg a (hp 5)))

public theorem odd_profile_flip :
    Parity.discrepancy 3 < 0 ∧ Parity.discrepancy 4 < 0 ∧
      0.0006028 < Parity.discrepancy 5 := by
  have a : Parity.discrepancy 4 = Affine.balance 4 := by
    rw [Parity.discrepancy,Parity.profile,ite_eq_right (by decide),sub_zero]
  rw [a]
  refine ⟨by linarith [Parity.discrepancy_three.2],Five.changes.1,?_⟩
  rw [Parity.discrepancy,Parity.profile,ite_eq_left (by decide),
    show Nat.totient 5 = 4 by decide]
  push_cast
  linarith [Five.positive,Real.pi_gt_d20]

end Candidate.Orbit

end
end MandelbrotArea.Periods.RadialSum
