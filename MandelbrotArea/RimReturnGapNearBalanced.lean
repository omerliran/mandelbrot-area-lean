module

public import MandelbrotArea.RimReturnGapNearSelect
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Boundedly many short guided periods control every weak visit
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace NearlyNeutral
variable {N : ℕ}

public theorem balanced (t : 1 ≤ T) (p : 0 < κ) (w : 32768*κ ≤ 1)
    (v : 1024*κ*(T+1) ≤ 1) {e : ℝ → ℝ} (u : ∀ α > 0, α ≤ 1 → 0 < e α ∧ e α ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c x : ℂ} {k j : ℕ} {L : ℝ}, Base c k L →
        InfiniteReturns c → j ≤ k+1 → AtPoint c x j L θ → dist x c ≤ T*L^2 →
        ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ i ≤ j, ∃ m,
          Balanced c k i m L (T+1) κ (e α) α ∧ dist (critical m c) x ≤ e α*L^2 := by
  obtain ⟨N,G⟩ := Base.label_ceiling p (by linarith only [w])
  have Y (n b : ℕ) (h : N ≤ n+b) :
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        ∀ {c x : ℂ} {k j : ℕ} {L : ℝ}, Base c k L →
          InfiniteReturns c → j ≤ k+1 → AtPoint c x j L θ → dist x c ≤ T*L^2 →
          High c k L κ b j → ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ i ≤ j, ∃ m,
            Balanced c k i m L (T+1) κ (e α) α ∧ dist (critical m c) x ≤ e α*L^2 := by
    induction n generalizing b with
    | zero =>
      refine ⟨1,one_pos,le_rfl,?_⟩
      intro c x k j L B s _ _ _ H
      obtain ⟨I,l,F⟩ := H
      have := G (I:=I) B s (fun q a ↦ (F q a).2)
      omega
    | succ n ih =>
      obtain ⟨d,a,v₀,F⟩ := ih (b+1) (by omega)
      have D : 0 < d/128 := by positivity
      have M : d/128 ≤ 1 := by linarith only [v₀]
      obtain ⟨θ,l,z,J⟩ := step t p w v a v₀ (u _ D M).1 (u _ D M).2
      refine ⟨θ,l,z,?_⟩
      intro c x k j L B s m h₀ r W
      rcases J B s m h₀ r with A|⟨b₀,O,K,i,I,V⟩
      · exact ⟨_,D,M,A⟩
      obtain ⟨α,g,y,i₀,Z,X⟩ := F B s ((I.le.trans O).trans m) V r ((W.mono O).insert K I)
      exact ⟨α,g,y,i₀,Z.trans (I.le.trans O),X⟩
  obtain ⟨θ,l,z,J⟩ := Y N 0 le_rfl
  refine ⟨θ,l,z,?_⟩
  intro c x k j L B s m h r
  exact J B s m h r ⟨∅,by simp⟩

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
