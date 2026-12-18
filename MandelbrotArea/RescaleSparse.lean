module

public import MandelbrotArea.RescaleDivides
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
# Sparsity of gains along bounded derivative times
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts
variable {V : Set ℂ}

public theorem block_labels (s : InfiniteReturns c) (e : ¬ Ample c) (t : Level c p U V)
    (a : 0 < A) (v : 0 < δ) (m : ℕ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → ∀ j, n ≤ j → j ≤ n+m →
      δ ≤ gain c j → p ∣ j+1 := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (divides s e t
    (by positivity : 0 < 4^m*A) v)
  filter_upwards [eventually_ge_atTop N] with n d
  intro w j l r
  apply h j (by omega)
  have o := dyn_bound s.exceptional_mem.1 (n+1) (j-n)
  rw [show j-n+(n+1) = j+1 by omega] at o
  exact o.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) w
    (norm_nonneg _) (by positivity))

/-- A block of any fixed length starting at a late bounded derivative
time has at most one gain above the specified threshold. -/
public theorem sparse (s : InfiniteReturns c) (e : ¬ Ample c)
    (a : 0 < A) (v : 0 < δ) (m : ℕ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A →
      ∀ i j, n ≤ i → i < j → j ≤ n+m → gain c i < δ ∨ gain c j < δ := by
  obtain ⟨p,l,U,V,t⟩ := frequently_atTop.mp (infinite_iff.mp s) (m+1)
  filter_upwards [block_labels s e t a v m] with n h
  intro b i j x y z
  by_contra! k
  have g := Nat.dvd_sub (h b j (by omega) z k.2) (h b i x (by omega) k.1)
  have f := Nat.le_of_dvd (by omega) g
  omega

public theorem repeated_coverage (s : InfiniteReturns c) (a : 0 < A) (v : 0 < δ) (m : ℕ)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧
      ∃ i j, n ≤ i ∧ i < j ∧ j ≤ n+m ∧ δ ≤ gain c i ∧ δ ≤ gain c j) : Ample c := by
  by_contra e
  obtain ⟨_,⟨b,i,j,x,y,z,l,r⟩,d⟩ := (h.and_eventually (sparse s e a v m)).exists
  exact (d b i j x y z).elim l.not_gt r.not_gt

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
