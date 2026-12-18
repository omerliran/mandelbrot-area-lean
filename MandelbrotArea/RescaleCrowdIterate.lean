module

public import MandelbrotArea.RescaleCrowdBound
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
# Iterating the alternative at the same initial time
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

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public lemma Bounded.next (h : Bounded c n m A C) (v : Bounded c n n (C^2) K) :
    Bounded c n (m+(n+1)) A K := by
  intro z u
  rw [show m+(n+1) = n+(m+1) by omega,iterate_add_apply,iterate_succ_apply']
  apply v
  rw [mem_closedBall,quad,dist_eq_norm,add_sub_cancel_right,norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _ u) _

/-- An increasing family of obstructions whose absence gives a
uniform bound on every prescribed scaled disk. -/
public structure Criterion (B : ℝ) (P : ℂ → ℕ → ℝ → Prop) : Prop where
  mono : ∀ {c : ℂ} {n : ℕ} {L K : ℝ}, P c n L → L ≤ K → P c n K
  bound : ∀ {A : ℝ}, 1 ≤ A →
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Shielded c n B → ¬P c n L → Bounded c n n A C

public theorem criterion (N : ℕ) (b : 1 ≤ B) :
    Criterion B (fun c n L ↦ Many c n N L) :=
  ⟨fun h l ↦ h.mono l,fun a ↦ one_step N b a⟩

variable {P : ℂ → ℕ → ℝ → Prop}

/-- The alternatives for different multiples all refer to branches of
the first return map. No condition is imposed on later returns. -/
public theorem Criterion.iterate (Z : Criterion B P) (k : ℕ) (a : 1 ≤ A) :
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Shielded c n B → ¬P c n L → Bounded c n (n+k*(n+1)) A C := by
  induction k with
  | zero => simpa only [zero_mul,Nat.add_zero] using Z.bound a
  | succ k ih =>
    obtain ⟨L,C,l,t,G⟩ := ih
    obtain ⟨M,D,u,v,H⟩ := Z.bound (one_le_pow₀ t (n:=2))
    refine ⟨max L M,D,l.trans (le_max_left _ _),v,?_⟩
    intro c n s h f
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (G s h (fun e ↦ f (Z.mono e (le_max_left _ _)))).next
      (H s h (fun e ↦ f (Z.mono e (le_max_right _ _))))

public theorem iterate (N k : ℕ) (b : 1 ≤ B) (a : 1 ≤ A) :
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Shielded c n B → ¬Many c n N L → Bounded c n (n+k*(n+1)) A C := by
  exact (criterion N b).iterate k a

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
