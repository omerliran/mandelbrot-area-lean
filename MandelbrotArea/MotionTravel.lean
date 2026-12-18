module

public import MandelbrotArea.WalkShift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Covering bounded distances by the shrinking steps

The harmonic series allows the initial step size to depend on the
endpoint bounds, with no restriction on the total distance.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

variable {U : Set ℂ}

public lemma split (c : Convex ℝ U) (p : a ∈ U) (y : x ∈ U)
    (v : 0 ≤ B) (w : 0 < L) (d : dist a x ≤ B+L) :
    ∃ z ∈ U, dist a z ≤ B ∧ dist x z ≤ L := by
  let t := B/(B+L)
  have b : 0 ≤ t := div_nonneg v (by positivity)
  have l : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have e : t*(B+L) = B := div_mul_cancel₀ _ (by positivity)
  refine ⟨AffineMap.lineMap a x t,c.lineMap_mem p y ⟨b,l⟩,?_⟩
  rw [dist_comm a,dist_comm x,dist_lineMap_left,dist_lineMap_right,Real.norm_of_nonneg b,
    Real.norm_of_nonneg (sub_nonneg.mpr l)]
  exact ⟨(mul_le_mul_of_nonneg_left d b).trans_eq e,
    (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr l)).trans_eq (by linarith)⟩

@[expose] public def span (m n : ℕ) := ∑ i ∈ Finset.range n, step (m+i)

public lemma span_nonneg (m n : ℕ) : 0 ≤ span m n :=
  Finset.sum_nonneg (fun _ _ ↦ (step_pos _).le)

public theorem span_covers (m : ℕ) (L : ℝ) : ∃ n, L ≤ span m n := by
  have s := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,d⟩ := ((s.const_mul_atTop (step_pos m)).eventually_ge_atTop L).exists
  refine ⟨n,d.trans ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [step,step,one_div_mul_one_div]
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  linarith [show 0 ≤ (i:ℝ)*m by positivity]

public theorem travel {P : ℕ → ℂ → Prop} (c : Convex ℝ U) (p : a ∈ U)
    (t : 0 < R) (v : P 0 a) (w : ∀ j, ∀ z ∈ U, ∀ y ∈ U,
      dist y z ≤ R*step (m+j) → P j z → P (j+1) y)
    (k : x ∈ U) (d : dist a x ≤ R*span m n) : P n x := by
  induction n generalizing x with
  | zero =>
    simp [span] at d
    rwa [← d]
  | succ i ih =>
    rw [span,Finset.sum_range_succ,mul_add] at d
    obtain ⟨z,b,s,r⟩ := split c p k (mul_nonneg t.le (span_nonneg m i))
      (mul_pos t (step_pos _)) d
    exact w _ z b x k r (ih b s)

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
