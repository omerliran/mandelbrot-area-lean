module

public import MandelbrotArea.RescaleFactorPrefix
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
# Bounded return at the preceding multiple of a shortest enclosed period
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

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

public theorem multiple (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c a : ℂ} {n q : ℕ} {D : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (4*D) (n+1)) → Shielded c n B →
      a ∈ solid (band S D) → q ≤ n → critical q a = 0 →
      (∀ x ∈ solid (band S D), ∀ i < q, critical i x ≠ 0) →
      ∃ j ≤ n, j+1 = (q+1)*((n+1)/(q+1)) ∧ critical j a = 0 ∧ AtScale c j n A := by
  obtain ⟨A,d,F⟩ := prefix_bound l b
  refine ⟨A,b.trans d,?_⟩
  intro c a n q D S s p z g m y R h o j e X
  have k := Nat.div_pos (Nat.succ_le_succ j) (Nat.succ_pos q)
  obtain ⟨i,u⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (Nat.succ_pos _) k).ne'
  have t := Nat.mod_add_div (n+1) (q+1)
  rw [u] at t
  obtain ⟨_,_,E,_⟩ := Circuit.quotient q ((n+1)/(q+1))
  have Z := E a
  rw [u,zero_start,e,zero_mul] at Z
  refine ⟨i,by omega,u.symm,Z,?_⟩
  rcases Nat.eq_zero_or_pos ((n+1)%(q+1)) with v|v
  · rw [show i=n by omega]
    exact increase (shield h) d
  obtain ⟨r,W⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  have N := Nat.mod_lt (n+1) (Nat.succ_pos q)
  rw [W] at N
  exact F s p z g m y R h o (i:=r) (by omega) Z (fun x v t k ↦ X x v t (k.trans_lt (Nat.lt_of_succ_lt_succ N)))

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
