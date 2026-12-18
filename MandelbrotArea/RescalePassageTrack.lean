module

public import MandelbrotArea.RescalePassagePairs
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
# Logarithms attached to all earlier moving preimages
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

@[expose] public def Track (a : ℂ) (R : ℝ) (n : ℕ) (g F : ℂ → ℂ) :=
  F = (fun _ ↦ 0) ∨ ∃ i < n, ∃ Y, Pull a R i Y ∧
    ∀ z ∈ ball a R, (1-exp (F z))*(Y z-z) = g z-z

public lemma off (u : clear a R (n+1)) (h : Pull a R n g)
    (l : (1-exp t)*(w-z) = g z-z) (y : z ∈ ball a R) :
    exp t ≠ 1 := by
  intro e
  rw [e,sub_self,zero_mul] at l
  exact h.ne u (Nat.lt_succ_self n) z y (sub_eq_zero.mp l.symm)

public lemma split (u : clear a R (n+1)) (h : Pull a R n g)
    (l : Track a R n g F) (k : Track a R n g G) :
    (∀ z ∈ ball a R, exp (F z) = exp (G z)) ∨
    (∀ z ∈ ball a R, exp (F z) ≠ exp (G z)) := by
  rcases l with rfl|⟨i,b,Y,v,t⟩ <;> rcases k with rfl|⟨j,d,Z,w,s⟩
  · exact Or.inl (fun _ _ ↦ rfl)
  · exact Or.inr (fun _ y ↦ fun e ↦ off u h (s _ y) y (e.symm.trans Complex.exp_zero))
  · exact Or.inr (fun _ y ↦ fun e ↦ off u h (t _ y) y (e.trans Complex.exp_zero))
  by_cases m : ∀ z ∈ ball a R, exp (F z) ≠ exp (G z)
  · exact Or.inr m
  push Not at m
  obtain ⟨x,q,e⟩ := m
  have p := (t _ q).trans (s _ q).symm
  rw [← e] at p
  have E := sub_left_inj.mp (mul_left_cancel₀ (sub_ne_zero.mpr (off u h (t _ q) q).symm) p)
  have U := (agreement u q (b.le.trans (Nat.le_succ _)) (d.le.trans (Nat.le_succ _)) v w E).2
  left
  intro z y
  have p := (t _ y).trans (s _ y).symm
  rw [← U y] at p
  exact sub_right_inj.mp (mul_right_cancel₀
    (sub_ne_zero.mpr (v.ne u (b.trans (Nat.lt_succ_self n)) z y)) p)

public lemma ratio (u : clear a R (n+1)) (h : Pull a R n g)
    (b : i < n) (v : Pull a R i Y) :
    Omits (fun z ↦ (Y z-g z)/(Y z-z)) a R := by
  have t := b.trans (Nat.lt_succ_self n)
  have l : ∀ z ∈ ball a R, Y z - z ≠ 0 :=
    fun _ y ↦ sub_ne_zero.mpr (v.ne u t _ y)
  refine ⟨fun _ y ↦ ((v.ana _ y).sub (h.ana _ y)).div
    ((v.ana _ y).sub analyticAt_id) (l _ y),?_,?_⟩
  · intro z y
    exact div_ne_zero (sub_ne_zero.mpr (fun e ↦ (b.ne
      (agreement u y t.le (Nat.le_succ _) v h e).1))) (l _ y)
  intro z y e
  exact h.ne u (Nat.lt_succ_self _) _ y (sub_right_inj.mp ((div_eq_one_iff_eq (l _ y)).mp e))

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
