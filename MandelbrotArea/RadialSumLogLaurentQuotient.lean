module

public import MandelbrotArea.RadialSumLogLaurentField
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
# The all-period Laurent sums are rational functions over the rationals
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

namespace Post.Laurent

open Polynomial

@[expose] public def domain : Set ℂ :=
  {w | parameter w ≠ 0 ∧ 1-2*parameter w ≠ 0 ∧ 1-3/2*parameter w ≠ 0}

public lemma within (a : ‖w‖ < 1/40) (h : w ≠ 0) : w ∈ domain := by
  have b : 1-w ≠ 0 := sub_ne_zero.mpr fun e ↦ by
    rw [← e,norm_one] at a
    norm_num at a
  exact ⟨mul_ne_zero h (mul_ne_zero two_ne_zero (pow_ne_zero _ b)),
    Inverted.ne_two (mapped a),shift_ne (mapped a)⟩

public lemma rational_parameter : RationalOn domain parameter :=
  RationalOn.input.mul ((RationalOn.const q_two).mul
    (((RationalOn.const Q.one_mem).sub RationalOn.input).pow _))

public lemma rational_numerator (m : ℕ) :
    RationalOn domain (fun w ↦ numerator m (parameter w)) :=
  RationalOn.sum _ (fun i w ↦ initial m i * parameter w^i)
    (fun i _ ↦ (RationalOn.const (rational_initial m i)).mul (rational_parameter.pow i))

public theorem rational_part (m : ℕ) :
    RationalOn domain (fun w ↦ part m (parameter w)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    conv => arg 2; ext c; rw [part]
    apply RationalOn.div _ ((RationalOn.const Q.one_mem).sub
      ((RationalOn.const q_two).mul rational_parameter)) (fun _ a ↦ a.2.1)
    apply (rational_numerator _).add
    apply rational_parameter.mul
    exact RationalOn.sum _ (fun i : Fin m ↦ fun w ↦
      2*coeff root (m-i.val)*part i.val (parameter w)) (fun i _ ↦
        (RationalOn.const (Q.mul_mem q_two (rational_root.inside _))).mul (ih _ i.isLt))

public theorem rational_dual (m : ℕ) :
    RationalOn domain (fun w ↦ dual m (parameter w)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    conv => arg 2; ext c; rw [dual]
    apply RationalOn.div _ (rational_part 0) (fun w b ↦ ?_)
    · apply ((RationalOn.const (q_nat m)).mul (rational_part m)).sub
      exact RationalOn.sum _ (fun i : Fin m ↦ fun w ↦
        dual i.val (parameter w)*part (m-i.val) (parameter w)) (fun i _ ↦
          (ih _ i.isLt).mul (rational_part _))
    rw [part_zero]
    exact div_ne_zero b.2.2 b.2.1

public lemma rational_polynomial (m : ℕ) :
    RationalOn domain (fun w ↦ polynomial m (parameter w)) :=
  RationalOn.sum _ (fun i w ↦ coeff (main m) i * parameter w^i)
    (fun i _ ↦ (RationalOn.const ((rational_main m).inside i)).mul (rational_parameter.pow i))

public theorem rational_expression (m : ℕ) : RationalOn domain (expression m) := by
  have t : RationalOn domain (fun w ↦ -(1-w)^(m+1)) := by
    have d := (RationalOn.const (S:=domain) (Q.neg_mem Q.one_mem)).mul
      (((RationalOn.const Q.one_mem).sub RationalOn.input).pow (m+1))
    simpa only [neg_one_mul] using d
  exact ((((RationalOn.const q_two).div rational_parameter (fun _ h ↦ h.1)).pow _).mul
    (t.sub ((RationalOn.const (Q.add_mem (q_nat m) Q.one_mem)).mul
      (rational_polynomial m)))).sub (rational_dual (m+1))

public theorem quotient (m : ℕ) :
    ∃ P D : ℚ[X], ∀ w : ℂ, ‖w‖ < 1/40 → w ≠ 0 → aeval w D ≠ 0 ∧
      HasSum (fun U : ↑components ↦ ((central U).val⁻¹)^(m+1) -
        ((moved U (parameter w))⁻¹)^(m+1)) (aeval w P / aeval w D) := by
  obtain ⟨P,D,t⟩ := rational_expression m
  refine ⟨P,D,fun w b h ↦ ?_⟩
  obtain ⟨u,v⟩ := t w (within b h)
  rw [← v]
  exact ⟨u,all_negative_powers _ b⟩

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
