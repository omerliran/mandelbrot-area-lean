module

public import MandelbrotArea.RescaleTail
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
# Separation from every distinct preimage through later depths
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- For the last transition i → j, one point accounts for all
preimages in the disk through depth n-i-2, including depths after
the transition length j-i-1. -/
public structure Terminal (c w : ℂ) (n : ℕ) (B : ℝ) (i j : ℕ) : Prop extends
    Jump c w n B i j where
  late : ∀ p, j < i+1+p → i+1+p < n → ∀ y, (quad c)^[p] y = 0 →
    B*sqsize c w i < dist y c
  last : ∀ p, j+1+p < n → ∀ y, (quad c)^[p] y = 0 →
    B*sqsize c w j < dist y c

namespace Terminal
variable (t : Terminal c w n B i j)
include t

public lemma inside (e : B*dist x c < sqsize c w i) :
    x ∈ ball c (B*sqsize c w i) := by
  rw [mem_ball]
  linarith only [e,t.scale.positive,mul_le_mul_of_nonneg_right t.scale.large
    (dist_nonneg (x:=x) (y:=c)),mul_le_mul_of_nonneg_right t.scale.large t.scale.positive.le]

public lemma no_later (b : 144 ≤ B) : n ≤ j+1+gap i j := by
  obtain ⟨x,u,l⟩ := t.scale.zero
  by_contra! k
  have a := t.last _ k _ u
  have v := mem_ball.mp (t.inside l)
  linarith only [v,a,mul_le_mul_of_nonneg_left (t.increase b).le (by linarith : 0 ≤ B)]

public theorem unique (a : (quad c)^[gap i j] x = 0) (e : B*dist x c < sqsize c w i)
    (p : i+1+q < n) (z : (quad c)^[q] y = 0) (u : dist y c < B*sqsize c w i) :
    q = gap i j ∧ y = x := by
  have g : i+1+gap i j = j := by unfold gap; have := t.lt; omega
  rcases lt_trichotomy q (gap i j) with m|m|m
  · exact (t.scale.early_free m (mem_ball.mpr u) z).elim
  · subst q
    exact ⟨rfl,t.scale.univalent (mem_ball.mpr u) (t.inside e) (z.trans a.symm)⟩
  exact (u.not_ge (t.late q (by omega) p _ z).le).elim

public theorem isolated :
    ∃ x, (quad c)^[gap i j] x = 0 ∧
      ∀ q, i+1+q < n → ∀ y, (quad c)^[q] y = 0 → (q ≠ gap i j ∨ y ≠ x) →
        B^2 * dist x c < dist y c := by
  obtain ⟨x,u,l⟩ := t.scale.zero
  have b : 0 < B := by linarith only [t.scale.large]
  refine ⟨x,u,?_⟩
  intro q p y z g
  by_contra! m
  obtain ⟨rfl,rfl⟩ := t.unique u l p z (by
    linarith only [m,mul_lt_mul_of_pos_left l b])
  simp at g

end Terminal

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
