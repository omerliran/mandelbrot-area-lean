module

public import MandelbrotArea.SurgeryYoungClock
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Recovering an additive time scale from arbitrary partition sums
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

open Punctures.Contacts

variable {U : ℕ → ℝ} {p : ℝ}

/-- All nondecreasing partitions. The endpoints may be interior indices. -/
@[expose] public def Budget (J : ℕ → ℕ → ℝ) (n : ℕ) (A : ℝ) :=
  ∀ m (f : ℕ → ℕ), (∀ i < m, f i ≤ f (i+1)) → f m ≤ n →
    ∑ i ∈ Finset.range m, J (f i) (f (i+1)) ≤ A

@[expose] public def totals (J : ℕ → ℕ → ℝ) (k : ℕ) : Set ℝ :=
  {r | ∃ (m : ℕ) (f : ℕ → ℕ), (∀ i < m, f i ≤ f (i+1)) ∧ f m = k ∧
    (∑ i ∈ Finset.range m, J (f i) (f (i+1))) = r}

public lemma initial_total (J : ℕ → ℕ → ℝ) (i : ℕ) : 0 ∈ totals J i :=
  ⟨0,fun _ ↦ i,by simp,rfl,by simp⟩

public lemma more_total (u : r ∈ totals J i) (h : i ≤ j) :
    r + J i j ∈ totals J j := by
  obtain ⟨m,f,a,rfl,rfl⟩ := u
  let g (k : ℕ) := if k ≤ m then f k else j
  have e : g (m+1) = j := ite_eq_right (by omega)
  have d (k) (y : k ≤ m) : g k = f k := ite_eq_left y
  refine ⟨m+1,g,?_,e,?_⟩
  · intro k v
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with rfl|w
    · rw [e,d _ le_rfl];exact h
    rw [d _ w.le,d _ w]
    exact a _ w
  rw [Finset.sum_range_succ,e,d m le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun k b ↦ by
    have x := Finset.mem_range.mp b
    rw [d k x.le,d (k+1) x]

public theorem Budget.potential (h : Budget J n A) :
    ∃ U : ℕ → ℝ, U n-U 0 ≤ A ∧ ∀ i j, i ≤ j → j ≤ n → J i j ≤ U j-U i := by
  let U k := sSup (totals J k)
  have Q (i) (x : i ≤ n) (r) (y : r ∈ totals J i) : r ≤ A := by
    obtain ⟨m,f,g,rfl,rfl⟩ := y
    exact h m f g x
  have B (i) (x : i ≤ n) : BddAbove (totals J i) := ⟨A,fun _ ↦ Q i x _⟩
  refine ⟨U,?_,?_⟩
  · have w : U n ≤ A := csSup_le ⟨_,initial_total J n⟩ (Q _ le_rfl)
    have p : 0 ≤ U 0 := le_csSup (B 0 (Nat.zero_le n)) (initial_total _ _)
    linarith only [w,p]
  intro i j e y
  rw [le_sub_comm]
  apply csSup_le ⟨_,initial_total J i⟩
  intro r z
  exact le_sub_iff_add_le.mpr (le_csSup (B j y) (more_total z e))
end Young

end
end MandelbrotArea.Periods.Surgery
