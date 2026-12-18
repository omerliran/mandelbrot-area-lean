module

public import MandelbrotArea.RadialSumLogLaurentAll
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
# Arithmetic of the Taylor coefficients in the Laurent formula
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

@[expose] public def Q := (Rat.castHom ℂ).fieldRange

public lemma q_iff : z ∈ Q ↔ ∃ r : ℚ, (r:ℂ) = z := RingHom.mem_fieldRange

public lemma q_nat (n : ℕ) : (n:ℂ) ∈ Q := by
  exact q_iff.mpr ⟨n,by norm_num⟩

public lemma q_two : (2:ℂ) ∈ Q := by simp

public structure RationalJet (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  inside (n : ℕ) : coeff f n ∈ Q

namespace RationalJet

public lemma const (h : z ∈ Q) : RationalJet (fun _ ↦ z) := by
  refine ⟨analyticAt_const,fun n ↦ ?_⟩
  cases n with
  | zero => rw [Reversion.zero]; exact h
  | succ n => rw [Gap.const_coeff]; exact Q.zero_mem

public lemma add (u : RationalJet f) (v : RationalJet g) :
    RationalJet (fun c ↦ f c + g c) := by
  refine ⟨u.analytic.fun_add v.analytic,fun n ↦ ?_⟩
  rw [coeff_add u.analytic v.analytic]
  exact Q.add_mem (u.inside _) (v.inside _)

public lemma mul (u : RationalJet f) (v : RationalJet g) :
    RationalJet (fun c ↦ f c * g c) := by
  refine ⟨u.analytic.fun_mul v.analytic,fun n ↦ ?_⟩
  rw [coeff_mul u.analytic v.analytic]
  exact Q.sum_mem fun i _ ↦ Q.mul_mem (u.inside _) (v.inside _)

public lemma pow (u : RationalJet f) (n : ℕ) : RationalJet (fun c ↦ f c ^ n) := by
  induction n with
  | zero => simpa using const Q.one_mem
  | succ n ih => simp only [pow_succ]; exact ih.mul u

public lemma div (u : RationalJet f) (v : RationalJet g) (b : g 0 ≠ 0) :
    RationalJet (fun c ↦ f c / g c) := by
  let t := fun c ↦ f c / g c
  have h := u.analytic.fun_div v.analytic b
  have e : (fun c ↦ t c * g c) =ᶠ[𝓝 0] f := by
    filter_upwards [v.analytic.continuousAt.eventually_ne b] with c y
    exact div_mul_cancel₀ _ y
  refine ⟨h,fun n ↦ ?_⟩
  change coeff t n ∈ Q
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have d := coeff_congr e n
    rw [coeff_mul h v.analytic,Finset.sum_range_succ,Nat.sub_self,Reversion.zero] at d
    rw [(eq_div_iff b).mpr (eq_sub_of_add_eq' d)]
    refine Q.div_mem (Q.sub_mem (u.inside _) (Q.sum_mem fun i y ↦ Q.mul_mem
      (ih _ (Finset.mem_range.mp y)) (v.inside _))) ?_
    exact (Reversion.zero g) ▸ v.inside 0

public lemma inv (u : RationalJet f) (b : f 0 ≠ 0) : RationalJet (fun c ↦ (f c)⁻¹) := by
  simpa only [one_div] using (const Q.one_mem).div u b

public lemma input : RationalJet (fun c ↦ c) := by
  refine ⟨analyticAt_id,fun n ↦ ?_⟩
  have e := Potential.monomial 1 n
  rw [show (fun c : ℂ ↦ c) = (fun c ↦ c^1) by simp,e]
  split_ifs
  · exact Q.one_mem
  exact Q.zero_mem

end RationalJet

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
