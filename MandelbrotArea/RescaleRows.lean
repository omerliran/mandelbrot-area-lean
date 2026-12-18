module

public import MandelbrotArea.RescaleGrid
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# A discrete crossing principle by row sums
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

namespace Grid
open Paint

variable {X : ℕ → ℕ → Paint}

@[expose] public def Near (X : ℕ → ℕ → Paint) (n : ℕ) :=
  ∀ i j k l, i ≤ k → k ≤ i+1 → k ≤ n → j ≤ l → l ≤ j+1 → l ≤ n →
    Compatible (X i j) (X k l)

@[expose] public def row (X : ℕ → ℕ → Paint) (m j : ℕ) :=
  ∑ i ∈ Finset.range m, flow (X i j) (X (i+1) j)

public lemma balance (h : Near X n) (v : m ≤ n) (l : j < n) :
    row X m j + flow (X m j) (X m (j+1)) =
      flow (X 0 j) (X 0 (j+1)) + row X m (j+1) := by
  induction m with
  | zero => simp [row]
  | succ m ih =>
    have t : flow (X m j) (X (m+1) j) + flow (X (m+1) j) (X (m+1) (j+1)) =
        flow (X m j) (X m (j+1)) + flow (X m (j+1)) (X (m+1) (j+1)) := by
      apply square <;> apply h <;> omega
    have k := ih (by omega)
    simp only [row,Finset.sum_range_succ] at k ⊢
    omega

public theorem crossing (h : Near X n)
    (a : ∀ j ≤ n, X 0 j = west) (b : ∀ j ≤ n, X n j = east)
    (p : ∀ i ≤ n, X i 0 ≠ roof) (t : ∀ i ≤ n, X i n ≠ floor) : False := by
  have f (j) (v : j ≤ n) : row X n j = row X n 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have k := balance h (m:=n) le_rfl (show j < n by omega)
      rw [a _ v,a _ (by omega),b _ v,b _ (by omega),flat (by decide) (by decide),
        flat (by decide) (by decide),zero_add,add_zero] at k
      exact k.symm.trans (ih (by omega))
  have u : row X n n = 0 :=
    Finset.sum_eq_zero fun i m ↦ flat (t i (Finset.mem_range.mp m).le)
      (t _ (Finset.mem_range.mp m))
  have g (m) (v : m ≤ n) : row X m 0 = left (X 0 0) - left (X m 0) := by
    induction m with
    | zero => simp [row]
    | succ m ih =>
      have k := ih (by omega)
      unfold row at k ⊢
      rw [Finset.sum_range_succ,basic (p m (by omega)) (p _ v) (by apply h <;> omega),k]
      omega
  rw [f _ le_rfl,g _ le_rfl,a _ (by omega),b _ (by omega)] at u
  norm_num [left] at u

end Grid

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
