module

public import MandelbrotArea.RimReturnGapRotorRefine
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
# Finite descent for prescribed accuracies on regular disks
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

/-- The accuracy is allowed to depend on the size of the disk.
Each obstruction either realizes that accuracy or forces a new,
strictly shorter label. -/
public theorem stages (s : 1 ≤ T) (p : 0 < κ)
    (q : 32768*κ ≤ 1) (v : 1024*κ*(T+1) ≤ 1)
    {e : ℝ → ℝ} (w : ∀ α > 0, 0 < e α ∧ e α ≤ 1) (b : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ U : Finset ℝ, (∀ α ∈ U, 0 < α ∧ α ≤ 1) ∧
      ∀ {c : ℂ} {n k j : ℕ} {L η : ℝ}, Guided c n k L η →
        InfiniteReturns c → j ≤ k+1 → Witness c j L T θ →
        (∃ α ∈ U, ∃ i m, Balanced c k i m L (T+1) κ (e α) α) ∨
        ∃ I : Finset ℕ, b ≤ I.card ∧ (∀ a ∈ I, a ≤ j ∧ Label c k L κ a) := by
  classical
  induction b with
  | zero =>
    refine ⟨1,one_pos,le_rfl,∅,by simp,?_⟩
    intro c n k j L η H S J W
    exact Or.inr ⟨∅,by simp⟩
  | succ b ih =>
    obtain ⟨d,t,z,U,M,Z⟩ := ih
    have P : 0 < d/128 := by positivity
    obtain ⟨θ,g,h,A⟩ := refine_return s p q v t z (w _ P).1 (w _ P).2
    refine ⟨θ,g,h,insert (d/128) U,?_,?_⟩
    · intro α l
      rcases Finset.mem_insert.mp l with rfl|j
      · exact ⟨P,by linarith only [z]⟩
      exact M α j
    intro c n k j L η H S J W
    rcases A H S J W with X|⟨a,l,K,i,m,D⟩
    · exact Or.inl ⟨_,Finset.mem_insert_self _ _,X⟩
    rcases Z H S (m.le.trans (l.trans J)) D with ⟨α,R,B⟩|⟨I,y,Q⟩
    · exact Or.inl ⟨_,Finset.mem_insert_of_mem R,B⟩
    have f : a ∉ I := fun h ↦ m.not_ge (Q _ h).1
    refine Or.inr ⟨insert a I,by rw [Finset.card_insert_of_notMem f];omega,?_⟩
    intro u o
    rcases Finset.mem_insert.mp o with rfl|x
    · exact ⟨l,K⟩
    exact ⟨(Q _ x).1.trans (m.le.trans l),(Q _ x).2⟩

public theorem finite_disks (s : 1 ≤ T) (p : 0 < κ)
    (q : 32768*κ ≤ 1) (v : 1024*κ*(T+1) ≤ 1)
    {e : ℝ → ℝ} (w : ∀ α > 0, 0 < e α ∧ e α ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ U : Finset ℝ, (∀ α ∈ U, 0 < α ∧ α ≤ 1) ∧
      ∀ {c : ℂ} {n k j : ℕ} {L η : ℝ}, Guided c n k L η →
        InfiniteReturns c → j ≤ k+1 → Witness c j L T θ →
        ∃ α ∈ U, ∃ i m, Balanced c k i m L (T+1) κ (e α) α := by
  obtain ⟨b,B⟩ := label_ceiling p (by linarith only [q])
  obtain ⟨θ,g,h,U,M,Z⟩ := stages s p q v w b
  refine ⟨θ,g,h,U,M,?_⟩
  intro c n k j L η H S J W
  rcases Z H S J W with A|⟨I,y,Q⟩
  · exact A
  exact ((B (I:=I) H S (fun a l ↦ (Q a l).2)).not_ge y).elim

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
