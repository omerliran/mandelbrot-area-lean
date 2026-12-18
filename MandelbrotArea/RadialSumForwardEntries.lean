module

public import MandelbrotArea.RadialSumForwardTrace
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
# Recursive parameter coefficients of the matrix entries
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

@[expose] public def entry (p n m i : ℕ) (c : ℂ) :=
  (image c p n m).coeff i

public lemma odd_entry (h : ¬ Even (p+m)) (n i : ℕ) :
    entry p (n+1) m i = fun _ ↦ 0 := by
  funext c
  simp [entry,image,h]

public lemma even_entry (h : Even (p+m)) (n i : ℕ) :
    entry p (n+1) m i =
      fun c ↦ ∑ j ∈ Finset.range ((p+m)/2+1), factor p m j *
        (c^((p+m)/2-j)*entry p n j i c) := by
  funext c
  simp only [entry,image,ite_eq_left h,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,atom,mul_assoc]

public lemma entry_analytic (p n m i : ℕ) : AnalyticAt ℂ (entry p n m i) 0 := by
  induction n generalizing m with
  | zero => exact analyticAt_const (v:=((Polynomial.X:Polynomial ℂ)^m).coeff i)
  | succ n ih =>
    by_cases e : Even (p+m)
    · rw [even_entry e]
      exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.fun_mul
        ((analyticAt_id.fun_pow _).fun_mul (ih j))
    rw [odd_entry e]
    exact analyticAt_const

public lemma entry_coeff (h : Even (p+m)) (n i k : ℕ) :
    coeff (entry p (n+1) m i) k =
      ∑ j ∈ Finset.range ((p+m)/2+1), factor p m j *
        (if (p+m)/2-j ≤ k then coeff (entry p n j i) (k-((p+m)/2-j)) else 0) := by
  have b (j : ℕ) : AnalyticAt ℂ (fun c ↦ c^((p+m)/2-j) * entry p n j i c) 0 :=
    (analyticAt_id (𝕜:=ℂ) (z:=(0:ℂ))).fun_pow ((p+m)/2-j) |>.fun_mul
    (entry_analytic p n j i)
  rw [even_entry h,LogMean.Post.Laurent.sum_coeff _
    (fun j c ↦ factor p m j * (c^((p+m)/2-j) * entry p n j i c))
    (fun j _ ↦ analyticAt_const.fun_mul (b j))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Reversion.scale (b j),coeff_shift (entry_analytic p n j i)]

public lemma above_zero (d : p < m) (n : ℕ) :
    entry p (n+1) m m = fun _ ↦ 0 := by
  funext c
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [image]
  split
  · have e : (∑ j ∈ Finset.range ((p+m)/2+1),
        Polynomial.C (atom p m j c) * image c p n j).natDegree ≤ m-1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j l ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (bounded (by omega) ?_ _ _)
      rw [Finset.mem_range] at l
      omega
    omega
  rw [Polynomial.natDegree_zero]
  omega

public lemma central (p n : ℕ) : entry p n p p = fun _ ↦ ((2:ℂ)^(p+1))^n := by
  induction n with
  | zero => funext c; simp [entry,image]
  | succ n ih =>
    funext c
    rw [even_entry (Even.add_self p),show (p+p)/2=p by omega]
    dsimp only
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (show p < p+1 by omega)),ih]
    · simp only [factor,show (p+p)/2=p by omega,Nat.sub_self,Nat.choose_self,Nat.cast_one,
        pow_zero,mul_one,one_mul,pow_succ' ((2:ℂ)^(p+1))]
    intro j e l
    rw [Finset.mem_range] at e
    rw [entry,Polynomial.coeff_eq_zero_of_natDegree_lt (strict (by omega : j < p) c n)]
    ring

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
