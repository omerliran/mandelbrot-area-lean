module

public import MandelbrotArea.RadialSumRealPoleLevel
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
# Identifying the moving Laurent coefficient that contributes area
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.RealPole

open Susceptibility
open Lauricella (K)

open Polynomial

@[expose] public def entry (u : Node p) (k d : ℕ) :=
  Project.coefficientAt ((Project.exactNumerator (indexAt p k)).map (Rat.castHom ℂ))
    ((Project.exactPolynomial (indexAt p k)).map (Rat.castHom ℂ)) (Split.realPoint u) d

public theorem entry_eq (u : Node p) (l : d ≤ 2*k) :
    entry u k d = Project.mix (term u k) (term (Split.flip p u) k) (2*k-d) := by
  rw [entry,Project.coefficientAt,Project.exactNumerator_eq,Project.exactPolynomial_eq,Project.tag_eq]
  simp only [Project.form_eval]
  have h := Project.principal (label u k) (j:=d) (by rw [length]; exact Nat.lt_succ_of_le l)
  rw [length,Nat.add_sub_cancel,Project.piece,Project.site,Project.translate_mix] at h
  exact h

public theorem actual (u : Node p) (k : ℕ) :
    entry u k (2*k) = (‖column (k+1) u‖^2:ℝ) := by
  have e := Project.selected_residue (divides (positive u) k) u
  rw [time (positive u),Nat.mul_div_cancel_left _ (positive u)] at e
  rw [Project.residueAt,Project.exactPolynomial_eq,Project.tag_eq,
    Project.count_site (label u k),length,Nat.add_sub_cancel] at e
  rw [entry,Project.exactPolynomial_eq,Project.tag_eq]
  exact e

public theorem head (u : Node p) (k : ℕ) :
    entry u k 0 = ((2*k).choose k:ℂ)*2^k*((‖column 1 u‖^2:ℝ):ℂ)^(k+1)/(k+1:ℂ)^2 := by
  rw [entry_eq u (Nat.zero_le _),Nat.sub_zero,Project.mix,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega)),show 2*k-k=k by omega,
    highest,highest,Split.flip_column]
  · have t : Split.weight*(1-Split.weight)=2 := by linear_combination -Split.relation
    rw [mul_assoc _ (Split.weight^k),← mul_pow,t,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj,mul_pow]
    have y := Offset.number k
    field_simp
  intro i h d
  rcases lt_or_gt_of_ne d with l|l
  · rw [vanishes (Split.flip p u) (show k < 2*k-i by omega),mul_zero]
  rw [vanishes u l,mul_zero,zero_mul]

public theorem scale_free (u : Node p) (k : ℕ) :
    entry u k 0 = (4*((‖column 1 u‖^2:ℝ):ℂ))^(k+1) * Project.allPairs k (2*k) := by
  rw [head,Project.first,mul_pow,pow_succ (4:ℂ)]
  have e := Offset.number k
  field_simp
  rw [← pow_mul,show (2:ℂ)^(k*2)=4^k by rw [Nat.mul_comm,pow_mul]; norm_num]
  ring

end TracePair.RealPole

end
end MandelbrotArea.Periods.RadialSum
