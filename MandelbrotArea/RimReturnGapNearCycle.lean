module

public import MandelbrotArea.RimReturnGapNearOrbit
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
# Every sufficiently weak visit closes up near a shorter repelling cycle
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

public theorem available (η : ℝ) (t : 1 ≤ T) (p : 0 < κ) (w : 32768*κ ≤ 1)
    (v : 1024*κ*(T+1) ≤ 1) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {c x : ℂ} {k j : ℕ} {L : ℝ}, Base c k L →
        InfiniteReturns c → j ≤ k+1 → AtPoint c x j L θ → dist x c ≤ T*L^2 →
        ∃ q < j, Label c k L κ q ∧ ∃ z : ℂ, Cycle c z q ε ∧ dist z x < ε*L^2 ∧
          ∀ n, Guided c n k L η → dist (mulAt c z q) 1 < ε := by
  have A (α : ℝ) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      (0 < α → α ≤ 1 → ∀ {c x : ℂ} {i k m : ℕ} {L κ : ℝ}, Base c k L → InfiniteReturns c →
      Balanced c k i m L (T+1) κ d α → dist (critical m c) x ≤ d*L^2 →
      ∃ z : ℂ, Cycle c z (i-m) ε ∧ dist z x < ε*L^2 ∧
        ∀ n, Guided c n k L η → dist (mulAt c z (i-m)) 1 < ε) := by
    by_cases H : 0 < α ∧ α ≤ 1
    · obtain ⟨d,D,U,J⟩ := close η t H.1 H.2 e
      exact ⟨d,D,U,fun _ _ ↦ J⟩
    exact ⟨1,one_pos,le_rfl,fun a b ↦ (H ⟨a,b⟩).elim⟩
  choose d o r Q using A
  obtain ⟨θ,g,_,F⟩ := balanced t p w v (e:=d) (fun α _ _ ↦ ⟨o α,r α⟩)
  refine ⟨θ,g,?_⟩
  intro c x k j L B s b H m
  obtain ⟨α,l,z,i,I,m,Y,Z⟩ := F B s b H m
  have U := Y.start
  have P := Y.stop
  exact ⟨i-m,by omega,Y.label,Q _ l z B s Y Z⟩

public theorem short (t : 1 ≤ T) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ (η : ℝ) (b : ℕ) (ε : ℝ), 0 < ε →
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {k i : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
        0 < i → i ≤ k+1 → ‖dyn c i‖ ≤ θ → dist (critical i c) c ≤ T*L^2 →
        ∃ q < i, b*q ≤ i ∧ Label c k L κ q ∧
          ∃ z : ℂ, Cycle c z q ε ∧ dist z (critical i c) < ε*L^2 ∧
            ∀ n, Guided c n k L η → dist (mulAt c z q) 1 < ε := by
  let κ := 1/(32768*(T+1))
  have p : 0 < κ := by unfold κ; positivity
  have w : 32768*κ ≤ 1 := by unfold κ;field_simp;linarith only [t]
  have v : 1024*κ*(T+1) ≤ 1 := by unfold κ;field_simp;norm_num
  refine ⟨κ,p,by linarith only [w],?_⟩
  intro η b ε e
  obtain ⟨d,a,F⟩ := available η t p w v e
  obtain ⟨θ,g,H⟩ := Packet.fraction b t a
  refine ⟨θ,g,?_⟩
  intro c k i L B s l h u z
  obtain ⟨j,_,J,D,A,W⟩ := H B s l h u z
  obtain ⟨q,o,X⟩ := F B s (J.trans h) ⟨A,Packet.first_le.trans W⟩ z
  exact ⟨q,o.trans_le J,(Nat.mul_le_mul_left b o.le).trans D,X⟩

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
