module

public import MandelbrotArea.RimReturnGapPowerDiaFamily
public import MandelbrotArea.RimReturnGapSubperiodShort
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
# Cumulative changes over fixed multiples constrain all later visits together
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

public theorem cumulative (b : 1 ≤ B) (w : 1 ≤ K)
    (x : 0 < τ) (p : 0 < k) (q : ℕ) :
    ∃ T δ θ A : ℝ, ∃ N : ℕ, K < T ∧ 0 < δ ∧ 0 < θ ∧ 1 ≤ A ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+τ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ j < n, q*(j+1) ≤ n ∧
          ∃ R : ℝ, ∃ I : Finset ℕ, T*‖critical n c‖ ≤ R ∧ R ≤ 2*T*‖critical n c‖ ∧
            I.card ≤ N ∧ Family c n j K R δ θ A I := by
  obtain ⟨C,ε,v,_,G⟩ := Subperiod.short (q+1) b x p
  obtain ⟨T,δ,θ,A,N,t,d,e,a,Y⟩ := family b v w
  refine ⟨T,δ,θ,A,N,t,d,e,a,?_⟩
  intro c s h
  filter_upwards [G s.exceptional_mem.2 h] with n H
  intro P U
  obtain ⟨j,l,g,o,_⟩ := H P U
  rw [Nat.succ_mul] at l
  exact ⟨j,g,by omega,Y s P o⟩

public theorem cumulative_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (w : 1 ≤ K)
    (x : 0 < τ) (p : 0 < k) (q : ℕ)
    (h : ∀ T δ θ A : ℝ, ∀ N : ℕ, K < T → 0 < δ → 0 < θ → 1 ≤ A →
      ∃ᶠ n in atTop, Shielded c n B ∧
        (1+τ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
        ∀ j < n, q*(j+1) ≤ n →
          ∀ R : ℝ, ∀ I : Finset ℕ, T*‖critical n c‖ ≤ R → R ≤ 2*T*‖critical n c‖ →
            I.card ≤ N → ¬Family c n j K R δ θ A I) : Ample c := by
  by_contra u
  obtain ⟨T,δ,θ,A,N,t,d,e,a,Y⟩ := cumulative b w x p q
  obtain ⟨n,⟨z,f,l⟩,Z⟩ := ((h T δ θ A N t d e a).and_eventually (Y s u)).exists
  obtain ⟨j,o,r,R,I,L,W,M,V⟩ := Z z f
  exact l j o r R I L W M V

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
