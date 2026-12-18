module

public import MandelbrotArea.RecoverDifference
public import MandelbrotArea.RecoverVandermonde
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Uniqueness from exponentially many cancellations, one per center
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

variable {N : ℕ}

public lemma Agree.successor (h : Agree A B n)
    (t : ∀ m < (roots n).card,
      inverseTable A (n+1) (m+1) = inverseTable B (n+1) (m+1)) : Agree A B (n+1) := by
  have v (m : ℕ) (p : m < (roots n).card) :
      (∑ a ∈ roots n, (A (n+1) a.val - B (n+1) a.val) * a.val^m) = 0 := by
    rw [← h.inverse_difference,t m p,sub_self,mul_zero]
  intro a k u d
  rcases d.eq_or_lt with e|l
  · have j : a ∈ roots n := root_iff.mpr ⟨k,e.symm⟩
    rw [e]
    exact sub_eq_zero.mp (finite_power_test (s:=roots n)
      (h:=fun a ↦ A (n+1) a.val - B (n+1) a.val) Subtype.val_injective v a j)
  exact h _ _ u (Nat.le_of_lt_succ l)

public theorem Normal.unique (h : Normal A N) (b : Normal B N) : Agree A B N := by
  induction N with
  | zero =>
    intro a k v l
    exact (not_lt_of_ge l (Nat.mul_pos (by rw [cycle]; omega) v)).elim
  | succ n ih =>
    refine (ih (fun i t ↦ h i (by omega)) (fun i t ↦ b i (by omega))).successor ?_
    intro m l
    rw [h n (by omega) _ l,b n (by omega) _ l]

public theorem characterized : Normal A N ↔ Agree A residue N := by
  refine ⟨fun h ↦ h.unique (normalized N),?_⟩
  intro h n l m p
  rw [h.inverse (n:=n+1) l,normalized N n l m p]

public theorem Normal.strict (h : Normal A N) : budget A N < 1 :=
  finite_inequality (characterized.mp h)

public theorem Normal.exterior (h : Normal A N) (l : n+1 < 2^N) :
    read A N n = -(n:ℂ) * b n := read_through (characterized.mp h) l

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
