module

public import MandelbrotArea.RadialSumPairBinomial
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
# The maximal holomorphic pairing controls every fixed section of moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

open scoped Classical

public lemma budget_pos (n : ℕ) : 0 < budget n := zero_lt_one.trans_le (reserve n)

public theorem upper (h : States n) : ‖point h‖ ≤ budget n := by
  have t := norm_le_norm_sub_add (point h) 1
  rw [norm_one] at t
  exact t.trans (by linarith [below h])

public theorem strict (h : States n) (d : point h ≠ (budget n:ℂ)) :
    ‖point h‖ < budget n := by
  refine (upper h).lt_of_ne fun e ↦ d ?_
  have v := pow_le_pow_left₀ (norm_nonneg _) (below h) 2
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,e] at v
  simp only [map_one,mul_one] at v
  have r : (point h).re = budget n := le_antisymm
    ((Complex.re_le_norm _).trans_eq e) (by nlinarith)
  have b := congrArg (fun x : ℝ ↦ x^2) e
  rw [Complex.sq_norm,Complex.normSq_apply,r] at b
  apply Complex.ext
  · simpa using r
  rw [Complex.ofReal_im]
  nlinarith

public lemma mass_formula (n j : ℕ) :
    ((average n j:ℝ):ℂ) = (∑ h : States n, point h ^ j)/(count n:ℂ) := by
  rw [average,← joint_eq]
  push_cast
  rfl

public theorem average_bound (n j : ℕ) : (average n j:ℝ) ≤ budget n ^ j := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,mass_formula,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast count_pos n)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _h : States n, budget n ^ j :=
      Finset.sum_le_sum fun h _ ↦ by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (upper h) _
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,mul_comm]

@[expose] public def hit (h : States n) : ℝ := if point h = (budget n:ℂ) then 1 else 0

@[expose] public def frequency (n : ℕ) := (∑ h : States n, hit h)/(count n:ℝ)

public theorem frequency_pos (n : ℕ) : 0 < frequency n := by
  refine div_pos ?_ (by exact_mod_cast count_pos n)
  obtain ⟨h,e⟩ := state_extreme n
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=hit)
    (fun i _ ↦ by unfold hit; split_ifs <;> positivity) (Finset.mem_univ h))
  simp [hit,e]

public lemma hit_limit (h : States n) :
    Tendsto (fun j : ℕ ↦ (point h/(budget n : ℂ)) ^ j) atTop (𝓝 (hit h:ℂ)) := by
  have v := budget_pos n
  by_cases d : point h = (budget n:ℂ)
  · have e : (budget n : ℂ) ≠ 0 := by exact_mod_cast v.ne'
    simp [hit,d,div_self e]
  rw [hit,ite_eq_right d,Complex.ofReal_zero]
  refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg v.le,div_lt_one v]
  exact strict h d

public theorem concentration (n : ℕ) :
    Tendsto (fun j ↦ (average n j:ℝ)/(budget n ^ j)) atTop (𝓝 (frequency n)) := by
  have a := (tendsto_finsetSum Finset.univ (fun h _ ↦ hit_limit (n:=n) h)).div_const (count n:ℂ)
  have e : Tendsto (fun j ↦ (((average n j:ℝ)/(budget n ^ j) : ℝ) : ℂ))
      atTop (𝓝 (frequency n:ℂ)) := by
    simp only [frequency,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
    refine a.congr' (Eventually.of_forall fun j ↦ ?_)
    dsimp only
    rw [mass_formula,Complex.ofReal_pow]
    simp only [div_pow,← Finset.sum_div]
    ring
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp e

end TracePair

end
end MandelbrotArea.Periods.RadialSum
