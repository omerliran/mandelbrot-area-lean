module

public import MandelbrotArea.RimReturnGapRotorFinite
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
# Nearly neutral returns on a single uniform disk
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

/-- The short labels allow a uniform choice of disk size before the
accuracy is specified. Any extra restrictions on the guided samples
are preserved. -/
public theorem regular (s : 1 ≤ T) (S : InfiniteReturns c)
    {V : ℕ → ℕ → ℝ → ℝ → Prop}
    (w : ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ᶠ k in atTop, ∃ n L η,
      V n k L η ∧ Guided c n k L η ∧ ∃ j ≤ k+1, Witness c j L T d) :
    ∃ κ α : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ᶠ k in atTop, ∃ n L η,
        V n k L η ∧ Guided c n k L η ∧ ∃ i m, Balanced c k i m L (T+1) κ ε α := by
  have a := one_pos.trans_le s
  let κ : ℝ := 1/(32768*(T+1))
  have p : 0 < κ := by unfold κ; positivity
  have q : 32768*κ ≤ 1 := by unfold κ; field_simp; linarith only [s]
  have v : 1024*κ*(T+1) ≤ 1 := by unfold κ; field_simp; norm_num
  let A (α ε : ℝ) (k : ℕ) := ∃ n L η, V n k L η ∧ Guided c n k L η ∧
    ∃ i m, Balanced c k i m L (T+1) κ ε α
  suffices H : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ᶠ k in atTop, A α ε k by
    obtain ⟨α,g,h,E⟩ := H
    exact ⟨κ,α,p,by linarith only [q],g,h,E⟩
  by_contra F
  have B (α : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (0 < α → α ≤ 1 → ∀ᶠ k in atTop, ¬ A α ε k) := by
    by_cases G : 0 < α ∧ α ≤ 1
    · by_contra! D
      exact F ⟨α,G.1,G.2,fun ε e u ↦ (D ε e u).2.2⟩
    exact ⟨1,one_pos,le_rfl,fun l j ↦ (G ⟨l,j⟩).elim⟩
  choose e E using B
  obtain ⟨θ,b,d,U,y,D⟩ := finite_disks s p q v (e:=e)
    (fun α _ ↦ ⟨(E α).1,(E α).2.1⟩)
  have R : ∀ᶠ k in atTop, ∀ α ∈ U, ¬ A α (e α) k := by
    rw [eventually_all_finset]
    exact fun α l ↦ (E α).2.2 (y _ l).1 (y _ l).2
  obtain ⟨k,⟨n,L,η,u,h,j,l,J⟩,z⟩ := ((w θ b d).and_eventually R).exists
  obtain ⟨α,i,M⟩ := D h S l J
  exact z α i ⟨n,L,η,u,h,M⟩

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
