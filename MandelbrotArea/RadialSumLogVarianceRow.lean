module

public import MandelbrotArea.RadialSumLogVarianceBlock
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
# An exact projection inside the within-row variance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Variance

public abbrev Signal := ↑components → ℕ → ℂ

@[expose] public def signal (U : ↑components) (i : ℕ) : ℂ :=
  Test.entry lens U i - lensMean (period U * (i+1))

@[expose] public def image (U : ↑components) := transform (multiplier U) (signal U)

@[expose] public def read (F : Signal) (n : ℕ) (U : ↑components) :=
  F U (n/period U - 1)

@[expose] public def power (F : Signal) (n : ℕ) :=
  ∑ U ∈ row n, ‖read F n U‖^2

public lemma read_signal (h : U ∈ row n) :
    read signal n U = Test.channel lens n U - lensMean n := by
  obtain ⟨_,v,t⟩ := row_iff.mp h
  have y := Nat.div_pos (Nat.le_of_dvd t v) (period_pos U)
  rw [read,signal,Nat.sub_add_cancel y,Nat.mul_div_cancel' v,Test.channel]

public lemma variance_eq (n : ℕ) : power signal n = Test.variation lens lensMean n :=
  Finset.sum_congr rfl fun _ h ↦ by rw [read_signal h]

public theorem image_block (h : p ∈ periods n) :
    ∑ U ∈ Collar.block p, read image n U =
      (count p:ℂ) * (4/11 * mean n) -
        (3/88 * (2:ℂ)⁻¹^n + lensMean n/3) * mu p := by
  obtain ⟨v,t⟩ := Finset.mem_filter.mp h
  obtain ⟨d,u⟩ := Nat.mem_divisors.mp v
  have l := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero u) d) (Nat.pos_of_mem_divisors v)
  have e := transformed_sum t l
  rw [Nat.mul_div_cancel' d] at e
  let y : ℕ → ℂ := fun i ↦ lensMean (p*(i+1))
  have z (U : ↑components) (a : U ∈ Collar.block p) :
      read image n U = transform (multiplier U) (Test.entry lens U) (n/p-1) -
        transform (multiplier U) y (n/p-1) := by
    rw [read,image,Collar.mem_block.mp a,← transform_sub]
    unfold signal y
    simp only [Collar.mem_block.mp a]
  rw [Finset.sum_congr rfl z,Finset.sum_sub_distrib,e,mean_block t]
  unfold y
  rw [Nat.sub_add_cancel l,Nat.mul_div_cancel' d]
  ring

/-- Sum of the affine transform of the fluctuations on a complete row. -/
@[expose] public def crossSum (n : ℕ) : ℝ :=
  (row n).card * (4/11 * mean n) +
    (if 2 < n ∧ ¬ 2 ∣ n then 3/88 * (2:ℝ)⁻¹^n + lensMean n/3 else 0)

public theorem image_sum (n : ℕ) :
    ∑ U ∈ row n, read image n U = (crossSum n:ℂ) := by
  rw [row,Finset.sum_biUnion (separate n),Finset.sum_congr rfl (fun _ h ↦ image_block h),
    Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum,← row_count,
    sum_mu,crossSum]
  split_ifs <;> push_cast <;> ring

@[expose] public def gain (w : ℕ → ℝ) (n : ℕ) :=
  2*w n*crossSum n - (row n).card * w n ^ 2

public theorem gain_le (w : ℕ → ℝ) (n : ℕ) : gain w n ≤ power image n := by
  have e := congrArg Complex.re (image_sum n)
  simp only [Complex.re_sum,Complex.ofReal_re] at e
  have t (x : ℂ) : 2*w n*x.re - (w n)^2 ≤ ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg x.im,sq_nonneg (w n-x.re)]
  have b := Finset.sum_le_sum (s:=row n) (fun U _ ↦ t (read image n U))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,e,Finset.sum_const,nsmul_eq_mul] at b
  exact b

end Variance

end LogMean

end
end MandelbrotArea.Periods.RadialSum
