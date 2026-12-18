module

public import MandelbrotArea.RimReturnGapPowerDiaLocked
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
# A criterion using only inverse branches of the gain endpoint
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

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Diameter
open Contact
variable {N : ℕ}

variable {V₀ : ℝ}

@[expose] public def TestDisk (c x : ℂ) (n : ℕ) (R δ : ℝ) : Prop :=
  0 < R ∧ ‖x‖ ≤ (1-2*δ)*R ∧ dist (critical n c) x ≤ (1-2*δ)*R

@[expose] public def Direct (c x : ℂ) (n q : ℕ) (R δ : ℝ) : Prop :=
  ∃ m : ℕ, 2*q*(m+1) < n+1 ∧ critical m c ∈ ball x R ∧
    ∃ g, Window c x n m R δ g ∧ c ∈ g '' Renorm.disk

@[expose] public def Reflected (c x : ℂ) (n k q : ℕ) (R δ : ℝ) : Prop :=
  ∃ m : ℕ, k ≤ m ∧ 2*q*(m+1) < n+1 ∧ critical m c ∈ ball x R ∧
    ∃ g, Window c x n k R δ g ∧ -critical (m-k) c ∈ g '' Renorm.disk

@[expose] public def Opposing (c : ℂ) (n p k : ℕ) (A ε : ℝ) : Prop :=
  ∃ i : ℕ, 2*i+k < n-k ∧ p ∣ i+1 ∧
    dist (critical i c) (-critical (n-k) c) ≤ ε*‖critical (n-k) c‖ ∧
    A*‖dyn c i‖ < ‖dyn c (n-k)‖

@[expose] public def Test (c : ℂ) (n p q : ℕ) (δ A ε : ℝ) : Prop :=
  (∀ {x : ℂ} {R : ℝ}, TestDisk c x n R δ → Direct c x n q R δ) ∨
  ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ 2*q*(k+1) < n+1 ∧ Opposing c n p k A ε ∧
    ∀ {x : ℂ} {R : ℝ}, TestDisk c x n R δ →
      Direct c x n q R δ ∨ Reflected c x n k q R δ

public theorem Schedule.test (s : Schedule c n p q H₀ δ A η V₀) (e : η ≤ ε) :
    Test c n p q δ A ε := by
  obtain ⟨_,i,j,k,a,b,h,u,_,_,_,F⟩ := s
  have M {x R} (v : TestDisk c x n R δ) :
      Direct c x n q R δ ∨
      (2*q*(k+1) < n+1 ∧ Opposing c n p k A ε ∧ Reflected c x n k q R δ) := by
    obtain ⟨m,l,t,w,g,_,B,Y⟩ := F v.1 v.2.1 v.2.2
    have L : 2*q*(m+1) < n+1 := by rw [mul_assoc];omega
    rcases Y with ⟨_,G,_⟩|⟨o,_,G,R,_,H⟩
    · exact Or.inl ⟨m,L,w,g,G,B⟩
    refine Or.inr ⟨lt_of_le_of_lt (Nat.mul_le_mul_left (2*q) (Nat.succ_le_succ o)) L,
      ⟨i-k,by omega,?_,H.near.trans (mul_le_mul_of_nonneg_right e (norm_nonneg _)),H.drop⟩,
      m,o,L,w,_,G,R⟩
    rw [show i-k+1=i+1-k by omega]
    exact Nat.dvd_sub a b
  apply or_iff_not_imp_left.mpr
  intro D
  push Not at D
  obtain ⟨x,R,v,G⟩ := D
  obtain ⟨l,T,_⟩ := (M v).resolve_left G
  exact ⟨k,h.pos,b,l,T,fun W ↦ (M W).imp_right (fun a ↦ a.2.2)⟩

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
