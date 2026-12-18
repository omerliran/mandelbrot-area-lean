module

public import MandelbrotArea.RadialSumLogLaurentEuler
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
# The critical logarithmic derivative as a bivariate formal series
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

local notation "cf" => PowerSeries.coeff

public lemma sum_coeff {ι : Type} (s : Finset ι) (u : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (u i) 0) (j : ℕ) :
    coeff (fun c ↦ ∑ i ∈ s, u i c) j = ∑ i ∈ s, coeff (u i) j := by
  have a (i : ι) (t : i ∈ s) : ContDiffAt ℂ j (u i) 0 := (h i t).contDiffAt
  rw [coeff,iteratedDeriv_fun_sum a,Finset.sum_div]
  rfl

@[expose] public def collect (F : ℕ → ℂ → ℂ) : Double :=
  PowerSeries.mk fun j ↦ PowerSeries.mk fun n ↦ coeff (F n) j

public lemma collect_eq (F : ℕ → ℂ → ℂ) (j n : ℕ) :
    cf n (cf j (collect F)) = coeff (F n) j := by
  rw [collect,PowerSeries.coeff_mk,PowerSeries.coeff_mk]

public lemma collect_mul (F G : ℕ → ℂ → ℂ)
    (a : ∀ n, AnalyticAt ℂ (F n) 0) (b : ∀ n, AnalyticAt ℂ (G n) 0) (n j : ℕ) :
    cf n (cf j (collect F * collect G)) =
      coeff (fun c ↦ ∑ i ∈ Finset.range (n+1), F i c*G (n-i) c) j := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum,
    sum_coeff _ (fun i c ↦ F i c * G (n-i) c) (fun i _ ↦ (a i).fun_mul (b _))]
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,collect_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (coeff_mul (a _) (b _) _).symm

@[expose] public def orbit := collect sequence
@[expose] public def response := collect trace

public lemma nonzero : orbit ≠ 0 := by
  intro e
  have t := congrArg (fun U : Double ↦ cf 0 (cf 0 U)) e
  rw [orbit,collect_eq,Reversion.zero,sequence,jet,map_zero,map_zero] at t
  exact one_ne_zero t

public lemma row (n : ℕ) : (fun c ↦ ∑ i ∈ Finset.range (n+1), trace i c * sequence (n-i) c) =
    fun c ↦ (n:ℂ)*sequence n c := by
  funext c
  rw [Finset.sum_range_succ,Nat.sub_self,show sequence 0 c = 1 from rfl,mul_one]
  exact add_eq_of_eq_sub' (amplitude_rec c (root c) n)

public theorem response_eq : response * orbit = right orbit := by
  ext j n
  rw [response,orbit,collect_mul _ _ trace_analytic sequence_analytic,row,
    Reversion.scale (sequence_analytic _),right_coeff,euler_coeff,collect_eq]

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
