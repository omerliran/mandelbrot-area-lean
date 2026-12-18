module

public import MandelbrotArea.TreeFilterScore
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Counting distinct components using finitely many rows
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

open MeasureTheory

/-- All matrix entries use only the centers through row R. The auxiliary
points in F may be arbitrary, including additional centers. -/
@[expose] public def Passes (c : ℂ) (N R : ℕ) (B : ℝ) : Prop :=
  ∀ T ⊆ candidates R, T.card < N →
    ∃ n < R, ∃ F : Finset ℂ, T ⊆ F ∧ F.card ≤ n ∧ c ∉ F ∧
      expense c F (n+1) < ‖treeMass (n+1) c‖ * Real.sqrt B

variable {N R : ℕ} {B : ℝ}

public lemma Passes.count (v : Passes c N R B) (s : InfiniteReturns c) {k : ℕ} (e : k ≤ N) :
    ∃ T : Finset ↑centers, T.card = k ∧
      ∀ x ∈ T, x.val ∈ candidates R ∧ score c (componentOf x) < B := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨Y,r,b⟩ := ih (by omega)
    let T := Y.image (Subtype.val : ↑centers → ℂ)
    have p : T ⊆ candidates R := by
      intro a h
      obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp h
      exact (b _ m).1
    have t : T.card < N := by
      unfold T
      rw [Finset.card_image_of_injective _ Subtype.val_injective,r]
      exact e
    obtain ⟨n,g,F,d,l,u,o⟩ := v T p t
    obtain ⟨x,m,y,q⟩ := expose_center s l u o
    have a : x ∉ Y := fun z ↦ y (d (Finset.mem_image_of_mem _ z))
    refine ⟨insert x Y,by rw [Finset.card_insert_of_notMem a,r],?_⟩
    intro z f
    rcases Finset.mem_insert.mp f with rfl|f
    · obtain ⟨j,o,w⟩ := candidate_iff.mp m
      exact ⟨candidate_iff.mpr ⟨j,by omega,w⟩,q⟩
    exact b z f

public theorem Passes.components (v : Passes c N R B) (s : InfiniteReturns c) :
    ∃ T : Finset ↑components, T.card = N ∧
      ∀ U ∈ T, (dist c (central U).val)^2 * π ≤ B * volume.real U.val := by
  obtain ⟨Y,r,b⟩ := v.count s le_rfl
  refine ⟨Y.image componentOf,(Finset.card_image_of_injective _
    center_bijection.injective).trans r,?_⟩
  intro U m
  obtain ⟨x,d,rfl⟩ := Finset.mem_image.mp m
  refine (mul_le_mul_of_nonneg_left (center_estimate (componentOf x)).2 (sq_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (b _ d).2.le measureReal_nonneg

public theorem filtered_coverage (s : InfiniteReturns c) {K : ℝ} (p : 0 < K)
    (h : ∀ᶠ N : ℕ in atTop, ∃ R, Passes c N R (K*N)) : Ample c := by
  refine ⟨K,p,?_⟩
  filter_upwards [h] with N v
  obtain ⟨R,b⟩ := v
  exact b.components s

end
end MandelbrotArea.Periods.Susceptibility
