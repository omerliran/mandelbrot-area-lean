module

public import MandelbrotArea.RimReturnGapPowerDiaAnchorRates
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
# Finitely many return times and the complementary orbit segment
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

public structure Catalogue (c : ℂ) (k : ℕ) (T R δ θ A : ℝ) (N : ℕ) : Prop
    extends Book c k T R δ θ N where
  reflected : ∀ {i m l : ℕ}, i ≤ k → Arrow c i m R δ → i-m = l+1 → ReturnPair c k i l A

public theorem catalogue (b : 1 ≤ B) (w : 1 ≤ T) :
    ∃ δ θ A : ℝ, ∃ N : ℕ, 0 < δ ∧ 0 < θ ∧ 1 ≤ A ∧ ∀ {c : ℂ} {k : ℕ},
      InfiniteReturns c → Shielded c k B → ∃ R, Catalogue c k T R δ θ A N := by
  obtain ⟨δ,θ,N,d,y,Y⟩ := book b w
  obtain ⟨C,u,F⟩ := rates d
  obtain ⟨α,a,_,Q⟩ := Extension.base b
  have t := one_pos.trans_le w
  let γ := θ/(4*T)
  have g : 0 < γ := by unfold γ;positivity
  let D := 32*T/α^2
  let A := max (max 1 (4*C*T/γ)) (max (C/(2*α*γ)) (4*C*T*D))
  have L : max 1 (4*C*T/γ) ≤ A := le_max_left _ _
  have M : max (C/(2*α*γ)) (4*C*T*D) ≤ A := le_max_right _ _
  refine ⟨δ,θ,A,N,d,y,(le_max_left _ _).trans L,?_⟩
  intro c k s h
  obtain ⟨R,e⟩ := Y s h
  have X := Q s.exceptional_mem.2 h
  refine ⟨R,e,?_⟩
  intro i m l r B j
  obtain ⟨Z,G⟩ := e.anchor_rates X a t (B.anchor r)
  exact Diameter.reflected (norm_pos_iff.mpr (s.no_center k)) a g u t (X.earlier i r)
    (e.field.bound B.2.choose_spec.1) e.field.upper Z G j (F B)
    ((le_max_right _ _).trans L) ((le_max_left _ _).trans M) ((le_max_right _ _).trans M)

public theorem Catalogue.visit (h : Catalogue c k T R δ θ A N) (l : i ≤ k)
    (u : ‖critical i c‖ < T*‖critical k c‖) :
    ∃ m ∈ anchors c k R δ, m ≤ i ∧
      θ*((m:ℝ)+1)^3 < ((i:ℝ)+1)^3*‖dyn c (i+1)‖ ∧
      (∀ g, Window c 0 m m R δ g → Window c 0 i m R δ g) ∧
      (m = i ∨ ∃ j, j+m+1=i ∧ ReturnPair c k i j A) := by
  obtain ⟨m,⟨b,H,W,K⟩,_⟩ := h.assigned l (u.trans_le h.field.lower)
  refine ⟨m,b,H.1,W,K,?_⟩
  rcases H.1.eq_or_lt with f|f
  · exact Or.inl f
  exact Or.inr ⟨i-m-1,by omega,h.reflected l H (by omega)⟩

public theorem Catalogue.weak (h : Catalogue c k T R δ θ A N) (l : i ≤ k)
    (u : ‖critical i c‖ < T*‖critical k c‖) (e : ‖dyn c (i+1)‖ ≤ θ) :
    ∃ m ∈ anchors c k R δ, θ*((m:ℝ)+1)^3 < ((i:ℝ)+1)^3*‖dyn c (i+1)‖ ∧
      ∃ j, j+m+1=i ∧ ReturnPair c k i j A := by
  obtain ⟨m,b,_,W,_,K⟩ := h.visit l u
  refine ⟨m,b,W,K.resolve_left ?_⟩
  rintro rfl
  exact (h.strong _ b).not_ge e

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
