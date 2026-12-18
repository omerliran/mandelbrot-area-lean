module

public import MandelbrotArea.RadialSumForwardBounds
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
# A uniform exponential bound on every nonleading prime pair
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open LogMean Rotation
variable {r s : ℕ}

public lemma link_bound (t : q.Prime) (e : 0 < d) (v : 0 < k) (h : 1 < d*k)
    (b : r ∈ (q*d).divisors) (l : s ∈ (q*d).divisors) :
    ‖link (q-1) (q*d) k r s‖ ≤ 2^d * (5*(q:ℝ)) * 6^q := by
  by_cases i : link (q-1) (q*d) k r s = 0
  · rw [i,norm_zero]; positivity
  have j := t.pos
  have y := prime_link t (show q-1+1 < 2*q by omega) v b l i
  rw [link]
  split
  · rw [norm_mul,Complex.norm_conj]
    rw [show (6:ℝ)=(4:ℝ)*(3/2) by norm_num,mul_pow]
    rcases y with ⟨u,x⟩|⟨u,x⟩
    · rw [u,mul_comm,←mul_assoc]
      exact mul_le_mul (small_pair j e v h x) (wall_bound j h) (norm_nonneg _) (by positivity)
    rw [u,←mul_assoc]
    exact mul_le_mul (small_pair j e v h x) (wall_bound j h) (norm_nonneg _) (by positivity)
  rw [norm_zero]
  positivity

public theorem remainder_bound (t : q.Prime) (e : 0 < d) (v : 0 < k) (h : 1 < d*k) :
    ‖combined (q-1) (q*d) k‖ ≤ 2^d * (20*(q:ℝ)) * 6^q := by
  have a := t.pos
  have y := (Nat.mul_pos a e).ne'
  let A := ({q,d} : Finset ℕ)
  have l : A ⊆ (q*d).divisors := Finset.insert_subset
    (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,y⟩)
    (Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,y⟩))
  have g : (A.card:ℝ) ≤ 2 := by exact_mod_cast (show A.card ≤ 2 from Finset.card_le_two)
  rw [doublet t (show q-1+1 < 2*q by omega) v e]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun r x ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s z ↦ link_bound t e v h (l x) (l z)))))).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  have u := mul_le_mul g g (Nat.cast_nonneg _) (by norm_num)
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right u (by positivity)).trans ?_
  exact le_of_eq (by ring)

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
