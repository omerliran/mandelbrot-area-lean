module

public import MandelbrotArea.RescaleCorridor
public import MandelbrotArea.ContactCapacity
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
# A uniform number of steps by packing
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

open Contacts
variable {P : ℕ → ℂ → Prop}

/-- The step count can be bounded in terms of a packing number.
The predicate may change as each step is taken. -/
public theorem propagate (t : Capacity K ε m) (g : 0 < d)
    (v : ∀ z ∈ S, dist z a ≤ K*d) (h : Crossing S (ε*d) a x)
    (p : P 0 a) (y : ∀ i z, P i z → P (i+1) z)
    (u : ∀ i, ∀ z ∈ S, ∀ w ∈ S, dist z w ≤ ε*d → P i z → P (i+1) w) :
    P (2*m+1) x := by
  have f (i j : ℕ) (r : i ≤ j) (z) : P i z → P j z := by
    induction j, r using Nat.le_induction with
    | base => exact id
    | succ j _ ih => exact fun b ↦ y j z (ih b)
  by_contra e
  have k (i : Fin (m+1)) : ∃ z ∈ S, P (2*i.val+1) z ∧ ¬P (2*i.val) z := by
    by_contra! b
    apply e
    apply f (2*i.val) _ (by omega)
    apply h (P (2*i.val)) (f _ _ (Nat.zero_le _) _ p)
    exact fun z r w q l o ↦ b w q (u _ z r w q l o)
  choose F l b r using k
  have j (i o : Fin (m+1)) (e : i < o) : ε*d ≤ dist (F i) (F o) := by
    by_contra! Q
    exact r o (f (2*i.val+1+1) _ (by omega) _ (u _ _ (l i) _ (l o) Q.le (b i)))
  have q := t F g (fun i ↦ v _ (l i)) (fun i o k ↦ by
    rcases lt_or_gt_of_ne k with d|d
    · exact j i o d
    rw [dist_comm];exact j o i d)
  rw [Fintype.card_fin] at q
  omega

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
