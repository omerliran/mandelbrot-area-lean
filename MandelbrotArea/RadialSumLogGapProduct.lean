module

public import MandelbrotArea.RadialSumLogGapMotion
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
# Grading the Taylor expansion of a product and its inverse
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

namespace Gap

open Polynomial

variable {F G : ℂ → ℂ → ℂ}

/-- The family is graded at order q if its Taylor coefficients at that
order are supported on characters of binary degree q. -/
@[expose] public def Graded (n q : ℕ) (F : ℂ → ℂ → ℂ) :=
  Grade n q (fun z ↦ coeff (F z) q)

public lemma const_coeff (a : ℂ) (q : ℕ) : coeff (fun _ ↦ a) (q+1) = 0 := by
  simp [coeff,iteratedDeriv_const]

public lemma graded_const (a : ℂ) (n q : ℕ) : Graded n q (fun _ _ ↦ a) := by
  cases q with
  | zero => simpa only [Graded,Reversion.zero] using Grade.constant n a
  | succ q => simpa only [Graded,const_coeff] using Grade.zero n (q+1)

public lemma graded_linear (i n q : ℕ) :
    Graded n q (fun z c ↦ c*z^(2^i)) := by
  cases q with
  | zero => simpa only [Graded,Reversion.zero,zero_mul] using Grade.zero n 0
  | succ q =>
    unfold Graded
    simp only [Reversion.shift analyticAt_const]
    cases q with
    | zero => simpa only [Reversion.zero] using Grade.bit n i
    | succ q => simpa only [const_coeff] using Grade.zero n (q+1+1)

@[expose] public def middle (F G : ℂ → ℂ → ℂ) (q : ℕ) (z : ℂ) :=
  ∑ i ∈ Finset.range (q-1), coeff (F z) (i+1) * coeff (G z) (q-(i+1))

public lemma product (t : 0 < q) (a : AnalyticAt ℂ (F z) 0) (b : AnalyticAt ℂ (G z) 0) :
    coeff (fun c ↦ F z c * G z c) q = middle F G q z +
      coeff (F z) q * G z 0 + F z 0 * coeff (G z) q := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [coeff_mul a b,Finset.sum_range_succ',Finset.sum_range_succ,
    Nat.sub_self,Nat.sub_zero,Reversion.zero,Reversion.zero,middle,Nat.succ_eq_add_one,Nat.add_sub_cancel]

public lemma grade_middle
    (a : ∀ i < q, Graded n i F) (b : ∀ i < q, Graded n i G) :
    Grade n q (middle F G q) := by
  apply Grade.sum
  intro i h
  have u := Finset.mem_range.mp h
  have e := Grade.mul (a (i+1) (by omega)) (b (q-(i+1)) (by omega))
  rwa [Nat.add_sub_of_le (by omega : i+1 ≤ q)] at e

public lemma grade_product
    (a : ∀ z ∈ phases n, AnalyticAt ℂ (F z) 0)
    (b : ∀ z ∈ phases n, AnalyticAt ℂ (G z) 0)
    (u : ∀ q, Graded n q F) (v : ∀ q, Graded n q G) (q : ℕ) :
    Graded n q (fun z c ↦ F z c * G z c) := by
  have d : Grade n q (fun z ↦ ∑ i ∈ Finset.range (q+1),
      coeff (F z) i*coeff (G z) (q-i)) := by
    apply Grade.sum
    intro i h
    have e := Grade.mul (u i) (v (q-i))
    rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp h))] at e
  exact d.congr fun z h ↦ (coeff_mul (a _ h) (b _ h) q).symm

public lemma grade_inverse
    (a : ∀ z ∈ phases n, AnalyticAt ℂ (F z) 0)
    (e : ∀ z ∈ phases n, F z 0 = w) (t : w ≠ 0)
    (u : ∀ q, Graded n q F) (q : ℕ) :
    Graded n q (fun z c ↦ (F z c)⁻¹) := by
  let G := fun z c ↦ (F z c)⁻¹
  change Graded n q G
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases q with _|q
    · exact (Grade.constant n w⁻¹).congr fun z h ↦ by rw [Reversion.zero]; simp [G,e z h]
    have b := grade_middle (fun i _ ↦ u i) ih
    apply (Grade.scale (b.add (Grade.scale (u (q+1)) w⁻¹)) (-w⁻¹)).congr
    intro z h
    have p : F z 0 ≠ 0 := by rwa [e z h]
    have k := product (Nat.succ_pos q) (a z h) (G:=G) ((a z h).fun_inv p)
    have y : (fun c ↦ F z c * G z c) =ᶠ[𝓝 0] fun _ ↦ 1 := by
      filter_upwards [(a z h).continuousAt.eventually_ne p] with c l
      exact mul_inv_cancel₀ l
    rw [coeff_congr y,const_coeff,e z h,show G z 0 = w⁻¹ by simp [G,e z h]] at k
    apply mul_left_cancel₀ t
    rw [← mul_assoc,mul_neg,mul_inv_cancel₀ t]
    linear_combination k

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
