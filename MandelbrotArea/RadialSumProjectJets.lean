module

public import MandelbrotArea.RadialSumProjectDivision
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
# A finite rational input for every coefficient of the projected trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open LogMean.Post

@[expose] public def inverseJet : ℕ → ℕ → ℚ
  | 0 => fun j ↦ if j = 0 then 1 else 0
  | n+1 => divide (orbitJet n) (fun j ↦
      (2:ℚ)⁻¹ * if degreeOffset n ≤ j then inverseJet n (j-degreeOffset n) else 0)

public theorem inverseJet_eq (n j : ℕ) :
    (inverseJet n j:ℂ) = coeff (fun z ↦ reversed z n) j := by
  induction n generalizing j with
  | zero =>
    change (inverseJet 0 j:ℂ) = coeff (fun _ ↦ 1) j
    rw [inverseJet,constant]
    split <;> simp_all
  | succ n ih =>
    rw [inverseJet]
    apply divide_eq (reversed_at _) (reverse_analytic _) (reverse_zero _) (orbitJet_eq _)
    intro i
    have e : (fun z ↦ reversed z (n+1) * reverseOrbit n z) =ᶠ[𝓝 0]
        (fun z ↦ (2:ℂ)⁻¹ * (z^degreeOffset n * reversed z n)) := by
      filter_upwards [(reverse_analytic n).continuousAt.eventually_ne
        (show reverseOrbit n 0 ≠ 0 by rw [reverse_zero]; exact one_ne_zero)] with z h
      rw [Susceptibility.reversed]
      field_simp
    have u : AnalyticAt ℂ (fun z ↦ z^degreeOffset n * reversed z n) 0 :=
      (analyticAt_id.fun_pow _).fun_mul (reversed_at _)
    rw [coeff_congr e,Reversion.scale u,coeff_shift (reversed_at _),Rat.cast_mul,Rat.cast_inv]
    split <;> simp [ih]

@[expose] public def traceJet (n j : ℕ) : ℚ :=
  n * inverseJet n j - ∑ i ∈ Finset.range n, if _ : i < n then
    ∑ k ∈ Finset.range (j+1), traceJet i k * inverseJet (n-i) (j-k) else 0
termination_by n

public lemma traceJet_step (n j : ℕ) :
    traceJet n j = n * inverseJet n j - ∑ i ∈ Finset.range n,
      ∑ k ∈ Finset.range (j+1), traceJet i k * inverseJet (n-i) (j-k) := by
  rw [traceJet]
  congr 1
  exact Finset.sum_congr rfl fun _ h ↦ dite_eq_left (Finset.mem_range.mp h)

public lemma extracted_at (n : ℕ) :
    AnalyticAt ℂ (fun z ↦ extract n (reversed z)) 0 :=
  extract_analytic (B:=reversed) (fun _ ↦ rfl) reversed_at _

public lemma minus (h : AnalyticAt ℂ f 0) (u : AnalyticAt ℂ g 0) (j : ℕ) :
    coeff (fun z ↦ f z - g z) j = coeff f j - coeff g j := by
  simp only [sub_eq_add_neg,← neg_one_mul (g _),coeff_add h (analyticAt_const.fun_mul u),
    Reversion.scale u]
  ring

public theorem traceJet_eq (n j : ℕ) :
    (traceJet n j:ℂ) = coeff (fun z ↦ extract n (reversed z)) j := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    let F := fun (i : ℕ) (z : ℂ) ↦ extract i (reversed z) * reversed z (n-i)
    have u (i : ℕ) : AnalyticAt ℂ (F i) 0 := (extracted_at i).fun_mul (reversed_at _)
    conv_rhs => arg 1; ext z; rw [extract_rec n (show reversed z 0 = 1 from rfl)]
    rw [traceJet_step,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,inverseJet_eq,Rat.cast_sum,
      minus (f:=fun z ↦ (n:ℂ)*reversed z n) (analyticAt_const.fun_mul (reversed_at _))
        (Finset.analyticAt_fun_sum _ (fun i _ ↦ u i)),Reversion.scale (reversed_at _),
      Laurent.sum_coeff _ F (fun i _ ↦ u i)]
    congr 1
    refine Finset.sum_congr rfl fun i h ↦ ?_
    rw [Rat.cast_sum,coeff_mul (extracted_at _) (reversed_at _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Rat.cast_mul,ih _ (Finset.mem_range.mp h),inverseJet_eq]

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
