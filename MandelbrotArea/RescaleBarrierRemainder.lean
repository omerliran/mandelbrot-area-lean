module

public import MandelbrotArea.RescaleBarrierEqual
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
# A small dynamical derivative at the period remainder is necessary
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

namespace Barrier
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S : Set ℂ}

public theorem remainder (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∃ T : ℝ, 1 ≤ T ∧
    ∀ {c a : ℂ} {n q : ℕ} {D : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (6*D) (n+1)) → Shielded c n B →
      a ∈ solid S → q ≤ n → critical q a = 0 →
      (∀ x ∈ solid S, ∀ j < q, critical j x ≠ 0) →
      1 ≤ T*‖dyn a ((n+1)%(q+1))‖ ∨
        ∃ i < q, (n+1)%(q+1) = i+1 ∧ AtScale c i n C ∧ K*‖dyn c (i+1)‖ < 1 := by
  obtain ⟨U,u,F⟩ := reach l b
  have v : 1 ≤ 4*U := by linarith only [u,b]
  obtain ⟨C,t,G⟩ := reach l v
  have w := v.trans t
  refine ⟨C,w,?_⟩
  intro K _
  have k := w.trans (le_max_left C K)
  obtain ⟨T,r,H⟩ := stable l k
  refine ⟨T,k.trans r,?_⟩
  intro c a n q D S s p z g m y f h o j e X
  rcases Nat.eq_zero_or_pos ((n+1)%(q+1)) with d|d
  · left
    rw [d,show dyn a 0 = 1 from rfl,norm_one,mul_one]
    exact k.trans r
  obtain ⟨i,A⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  have J : (n+1)%(q+1) < q+1 := Nat.mod_lt _ (Nat.succ_pos _)
  rw [A] at J
  have V := Nat.lt_of_succ_lt_succ J
  have R := Circuit.remainder e (n+1)
  rw [A,zero_start,zero_start] at R
  have M : ∀ y ∈ S, clear y (3*D) (n+1) :=
    fun a j x t ↦ f a j x (ball_subset_ball (by linarith only [p]) t)
  have B₀ : ∀ x ∈ S, AtScale x n n U := fun x u ↦
    F s p z g M le_rfl y u (shield h)
  obtain ⟨x,Y,W⟩ := equal m o (fun t u ↦ X t u i V) R.symm B₀
  have P := G s p z g M (V.le.trans j) Y y W
  by_cases N : K*‖dyn c (i+1)‖ < 1
  · exact Or.inr ⟨i,V,A,P,N⟩
  left
  rw [A]
  have Q : Stable c i n (max C K) := ⟨increase P (le_max_left _ _),
    (not_lt.mp N).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  exact inverse m o (fun _ u _ a ↦ X _ u _ (a.trans_lt V))
    (fun _ u ↦ (H s p z g f (V.le.trans j) y u Q).2)

end Barrier

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
