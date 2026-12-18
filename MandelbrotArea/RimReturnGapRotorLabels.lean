module

public import MandelbrotArea.RimReturnGapRotorDrop
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The possible periods of a return obtained by descending to a small derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Rotor
variable {θ ν μ : ℝ}

/-- A period which also arises as the duration of a shorter guided
return at or below the reference scale. -/
@[expose] public def Label (c : ℂ) (k : ℕ) (L κ : ℝ) (q : ℕ) :=
  0 < q ∧ q ≤ k+1 ∧ ∃ i W, W ≤ L ∧ Guided c i (q-1) W κ

@[expose] public def span (κ : ℝ) := 1+(9*(1/κ^3)+16)
@[expose] public def slope (κ : ℝ) := 2*span κ*((8192*stretch (1-κ)^2)/κ^4)

public theorem Label.root (h : Label c k L κ q) (s : InfiniteReturns c) :
    ∃ x, ‖x‖ ≤ span κ * L ∧ (quad c)^[q] x = 0 ∧ ‖mulAt c x q‖ ≤ slope κ := by
  obtain ⟨l,_,i,W,p,H⟩ := h
  obtain ⟨x,_,j,m⟩ := H.opening (no_short s _)
  rw [Nat.sub_add_cancel l] at m
  have t := H.small
  exact ⟨x,j.trans (mul_le_mul_of_nonneg_left p (by positivity)),m.1,m.2.2⟩

public theorem label_count (h : Guided c n k L η) (s : InfiniteReturns c)
    (p : 0 < κ) (u : κ < 1) (y : ∀ q ∈ I, Label c k L κ q) :
    (I.card : ℝ) ≤ (32*span κ*slope κ)^2 := by
  have V (q : ℕ) : ∃ x, q ∈ I → ‖x‖ ≤ span κ * L ∧ (quad c)^[q] x = 0 ∧
      ‖mulAt c x q‖ ≤ slope κ := by
    by_cases t : q ∈ I
    · obtain ⟨x,v⟩ := (y q t).root s
      exact ⟨x,fun _ ↦ v⟩
    exact ⟨0,fun m ↦ (t m).elim⟩
  choose X b using V
  have P : 0 < span κ := by unfold span;positivity
  have U := one_pos.trans_le (stretch_one p u)
  have G : 0 < slope κ := by unfold slope;positivity
  apply h.root_count (X:=X) (d₀:=fun i ↦ i) P G (fun i t ↦ (b _ t).1)
    (fun i t ↦ ⟨(y i t).1,(y i t).2.1,(b _ t).2.1⟩) _ (fun i t ↦ (b _ t).2.2)
  intro i v j w l e
  have A := (b i v).2.1
  rw [e] at A
  rcases l.lt_or_gt with q|q
  · exact repeat_excluded s.exceptional_mem.2 q A (b j w).2.1
  exact repeat_excluded s.exceptional_mem.2 q (b j w).2.1 A

public theorem label_ceiling (p : 0 < κ) (u : κ < 1) :
    ∃ M : ℕ, ∀ {c : ℂ} {n k : ℕ} {L η : ℝ} {I : Finset ℕ},
      Guided c n k L η → InfiniteReturns c → (∀ q ∈ I, Label c k L κ q) →
      I.card < M := by
  obtain ⟨M,t⟩ := exists_nat_gt ((32*span κ*slope κ)^2)
  refine ⟨M,?_⟩
  intro c n k L η I h s y
  exact_mod_cast (label_count h s p u y).trans_lt t

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
