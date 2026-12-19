module

public import MandelbrotArea.RadialSumCandidateGridTwoNumerator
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
# Converting a certified numerator to area at both conjugate centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

namespace Blocks

open Orbit.Quadratic

variable {h t : ℕ} {C D : G} {s₀ : JetState} {z₀ : ℂ}

private lemma to_weight {A W : ℕ}
    (p : (t-W)*H^2*1000*L h^2 + 8*W^3*L h^2 ≤ 8000*W^3*A)
    (v : (A:ℝ)/(L h:ℝ)^2 ≤ x + 1/1000) :
    ((t-W:ℕ):ℝ)/H ≤ 8*((W:ℝ)/H)^3*x := by
  have u : 0 < (H:ℝ) := by norm_num [H]
  have a : ((t-W:ℕ):ℝ)*(H:ℝ)^2*1000*(L h:ℝ)^2 + 8*(W:ℝ)^3*(L h:ℝ)^2 ≤
      8000*(W:ℝ)^3*(A:ℝ) := by exact_mod_cast p
  have b : ((t-W:ℕ):ℝ)*(H:ℝ)^2 ≤ 8*(W:ℝ)^3*((A:ℝ)/(L h:ℝ)^2-1/1000) := by
    have l := pos h
    field_simp
    linarith only [a]
  have c := b.trans (mul_le_mul_of_nonneg_left (show (A:ℝ)/(L h:ℝ)^2-1/1000 ≤ x by
    linarith only [v]) (by positivity))
  field_simp
  linarith only [c]

private lemma weight {W A : ℕ}
    (p : (t-W)*H^2*1000*L h^2 + 8*W^3*L h^2 ≤ 8000*W^3*A)
    (v : (A:ℝ)/(L h:ℝ)^2 ≤ ‖numerator z n‖^2 + 1/1000)
    (d : (W:ℝ)/H*‖centerDerivative z n‖^2 ≤ 1) :
    ((t-W:ℕ):ℝ)/H * ‖centerDerivative z n‖^6 ≤ 8*‖numerator z n‖^2 := by
  have e := pow_le_pow_left₀ (by positivity) d 3
  rw [mul_pow,← pow_mul,one_pow] at e
  have k := mul_le_mul_of_nonneg_right (to_weight p v)
    (pow_nonneg (norm_nonneg (centerDerivative z n)) 6)
  have l := mul_le_mul_of_nonneg_left e (show 0 ≤ 8*‖numerator z n‖^2 by positivity)
  linarith only [k,l]

private lemma area_hit {W : ℕ} (k : W ≤ t) (d : dist z z₀ ≤ radius h)
    (v : critical n z = 0) (g : ∀ i < n, critical i z ≠ 0)
    (b : (W:ℝ)/H*‖centerDerivative z n‖^2 ≤ 1)
    (q : ((t-W:ℕ):ℝ)/H * ‖centerDerivative z n‖^6 ≤ 8*‖numerator z n‖^2) :
    Hits z₀ h n t := by
  let a : ↑centers := ⟨z,n,v⟩
  have i : index a = n := by
    obtain ⟨s,d⟩ := index_spec a
    rcases lt_trichotomy (index a) n with l|l|l
    · exact (g _ l s).elim
    · exact l
    · exact (d _ l v).elim
  have e : central (componentOf a) = a := center_bijection.1 (central_spec _)
  have u : period (componentOf a) = n+1 := by
    unfold index at i
    have l := period_pos (componentOf a)
    omega
  refine ⟨componentOf a,u,?_,by rw [e];exact d⟩
  have j : mass t = ((W:ℝ)/H+((t-W:ℕ):ℝ)/H)*π := by
    rw [mass,Nat.cast_sub k,← add_div,add_sub_cancel]
  rw [j]
  exact Orbit.Quadratic.area a (by rw [i];exact b) (by rw [i];exact q)

public theorem low_sound : Sound (fun n ↦ n ≤ 17) 40 (low 40) := by
  intro u j
  simp only [low,Bool.and_eq_true,decide_eq_true_eq] at j
  have k := j.1.2
  obtain ⟨v,b,a,f,g⟩ := through (s₀:=baseState 40 u.c) (start 40 u.c)
    (fun _ e ↦ first_close e) (by simpa using k) j.2
  rw [zero_add] at b a
  simp only [JetState.valid,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨q,_⟩,s⟩,r⟩,l⟩,p⟩ := g
  obtain ⟨M,⟨z,d,w,y,t⟩,c⟩ := witness (by omega) b q
  have N := (a z (by rwa [dist_eq_norm] at d)).lower f k r l
  have e : (v.first 40:ℝ)/H*‖centerDerivative z u.n‖^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) t _) (by positivity)).trans c
  have Q := weight p N e
  refine ⟨Nat.succ_le_succ k,area_hit s d w y e Q,area_hit s (z:=conj z) ?_ ?_ ?_ ?_ ?_⟩
  · simpa [dist_eq_norm,← map_sub] using d
  · simp [(reflected z u.n).1,w]
  · intro i hi
    simp [(reflected z i).1,y i hi]
  · simpa [centerDerivative,(reflected z u.n).2.1,(reflected z u.n).2.2.1,norm_mul] using e
  · simpa [centerDerivative,(reflected z u.n).2.1,(reflected z u.n).2.2.1,norm_mul,conjugate_num]
      using Q

end Blocks

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
