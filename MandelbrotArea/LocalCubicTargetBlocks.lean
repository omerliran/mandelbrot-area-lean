module

public import MandelbrotArea.LocalCubicTargetPacket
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

/-!
# Time intervals and angular proximity of complex derivatives
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

namespace Grouping
variable {I : Finset ℕ} {z₀ : ℕ → ℂ}
public lemma blocks (a : 0 < D) (b : 1 ≤ B)
    (u : ∀ i ∈ I, D ≤ ‖z₀ i‖ ∧ ‖z₀ i‖ ≤ (N:ℝ)^4*D)
    (l : ∀ i ∈ I, i < q*m)
    (t : ∀ i ∈ I, ∀ j ∈ I, i < j → j-i < m → ‖z₀ i‖ ≤ B * dist (z₀ i) (z₀ j)) :
    (I.card : ℝ) ≤ q*(N*(64*B)^2) := by
  induction q generalizing I with
  | zero =>
    have v : I = ∅ := Finset.eq_empty_of_forall_notMem fun i v ↦ by
      simpa using l i v
    simp [v]
  | succ q ih =>
    let f := fun i ↦ i < q*m
    let J := I.filter f
    let K := I.filter fun i ↦ ¬ f i
    have j := ih (I:=J) (fun i v ↦ u i (Finset.mem_filter.mp v).1)
      (fun i v ↦ (Finset.mem_filter.mp v).2)
      (fun i v k h ↦ t i (Finset.mem_filter.mp v).1 k (Finset.mem_filter.mp h).1)
    have z := annuli a b (I:=K) (N:=N) (fun i v ↦ u i (Finset.mem_filter.mp v).1)
      (fun i v k h e ↦ by
        obtain ⟨x,y⟩ := Finset.mem_filter.mp v
        have y' : ¬i < q*m := y
        have w := (Finset.mem_filter.mp h).1
        have r := l k w
        rw [Nat.succ_mul] at r
        exact t i x k w e (by omega))
    have y : J.card+K.card = I.card := Finset.card_filter_add_card_filter_not f
    rw [← y,Nat.cast_add,Nat.cast_succ]
    linarith only [j,z]

public theorem pair (a : 0 < D) (b : 1 ≤ B)
    (u : ∀ i ∈ I, D ≤ ‖z₀ i‖ ∧ ‖z₀ i‖ ≤ (N:ℝ)^4*D)
    (l : ∀ i ∈ I, i < q*m)
    (p : (q:ℝ)*(N*(64*B)^2) < I.card) :
    ∃ i ∈ I, ∃ j ∈ I, i < j ∧ j-i < m ∧ B*dist (z₀ i) (z₀ j) < ‖z₀ i‖ := by
  by_contra! h
  exact p.not_ge (blocks a b u l h)

end Grouping

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
