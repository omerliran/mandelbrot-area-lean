module

public import MandelbrotArea.RimReturnGapNearSift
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
# Weighted concentration at one periodic point on a shielded sample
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

public theorem marked_weighted (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
    (∀ {c : ℂ} {k : ℕ}, c ∉ attracting → Shielded c k B → Base c k (α*‖critical k c‖)) ∧
    ∀ (e : ℕ → ℝ), (∀ m, 0 < e m) →
      ∃ M : ℕ, ∀ u : ℕ, ∃ θ : ℝ, 0 < θ ∧
        ∀ {c : ℂ} {k : ℕ} {I : Finset ℕ} {g : ℕ → ℝ}, InfiniteReturns c → Shielded c k B →
        (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖dyn c (i+1)‖ ≤ θ) →
        (∀ i ∈ I, 0 ≤ g i) → 0 < ∑ i ∈ I, g i →
        ∃ m ≤ M, 0 < m ∧ ∃ y : ℕ × ℂ, ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
          (∑ i ∈ I, g i) ≤ (m:ℝ)*(∑ i ∈ V, g i) ∧
            Marked c k (α*‖critical k c‖) ((T/α)^2) κ m y ∧
            ∀ i ∈ V, Match c k u (α*‖critical k c‖) κ 1 (e m) i y := by
  obtain ⟨α,p,v,H⟩ := Extension.base b
  let A := (T/α)^2
  have a : 1 ≤ A := one_le_pow₀ ((one_le_div p).mpr (v.trans t))
  let κ := 1/(32768*(A+1))
  have r : 0 < κ := by unfold κ;positivity
  have w : 32768*κ ≤ 1 := by unfold κ;field_simp;linarith only [a]
  have z : 1024*κ*(A+1) ≤ 1 := by unfold κ;field_simp;norm_num
  refine ⟨α,κ,p,v,r,by linarith only [w],H,?_⟩
  intro e o
  obtain ⟨d,M,l,_,F⟩ := marked_sift 1 a r w z o
  refine ⟨M,?_⟩
  intro u
  obtain ⟨θ,g,U⟩ := Packet.fraction u a l
  refine ⟨θ,g,?_⟩
  intro c k I f s h Y X P
  have B := H s.exceptional_mem.2 h
  refine F B s ?_ X P
  intro i j
  obtain ⟨m,V,W⟩ := Y i j
  have E : dist (critical (i+1) c) c ≤ A*(α*‖critical k c‖)^2 := by
    unfold A
    rw [square_distance,← mul_pow,← mul_assoc,div_mul_cancel₀ _ p.ne']
    exact pow_le_pow_left₀ (norm_nonneg _) V 2
  obtain ⟨n,_,D,Q,J,Z⟩ := U B s (Nat.succ_pos _) (Nat.succ_le_succ m) W E
  exact ⟨E,n,D,by omega,Q,⟨∅,by simp⟩,J,Packet.first_le.trans Z⟩

public theorem weighted (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
    ∀ (e : ℕ → ℝ), (∀ m, 0 < e m) →
      ∃ M : ℕ, ∀ u : ℕ, ∃ θ : ℝ, 0 < θ ∧
        ∀ {c : ℂ} {k : ℕ} {I : Finset ℕ} {g : ℕ → ℝ}, InfiniteReturns c → Shielded c k B →
        (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖dyn c (i+1)‖ ≤ θ) →
        (∀ i ∈ I, 0 ≤ g i) → 0 < ∑ i ∈ I, g i →
        ∃ m ≤ M, 0 < m ∧ ∃ y : ℕ × ℂ, ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
          (∑ i ∈ I, g i) ≤ (m:ℝ)*(∑ i ∈ V, g i) ∧
            ∀ i ∈ V, Match c k u (α*‖critical k c‖) κ 1 (e m) i y := by
  obtain ⟨α,κ,p,v,r,w,_,E⟩ := marked_weighted b t
  refine ⟨α,κ,p,v,r,w,fun e o ↦ ?_⟩
  obtain ⟨M,F⟩ := E e o
  refine ⟨M,fun u ↦ ?_⟩
  obtain ⟨θ,h,G⟩ := F u
  refine ⟨θ,h,?_⟩
  intro c k I f s a m q l
  obtain ⟨z,r,P,y,V,U,Q,R,_,W⟩ := G s a m q l
  exact ⟨z,r,P,y,V,U,Q,R,W⟩

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
