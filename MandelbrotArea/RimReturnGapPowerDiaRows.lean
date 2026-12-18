module

public import MandelbrotArea.RimReturnGapPowerDiaRow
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
# Rows of visits from a single earlier return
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

public theorem rows (b : 1 ≤ B) (v : 1 ≤ C) (w : 1 ≤ K) (q : ℕ) :
    ∃ A θ : ℝ, 1 ≤ A ∧ 0 < θ ∧
      ∀ {c : ℂ} {n i j : ℕ}, InfiniteReturns c → Shielded c n B →
      ‖critical j c‖ ≤ C*‖critical n c‖ → i ≤ n → ‖critical i c‖ ≤ K*‖critical n c‖ →
      q*(j+1) ≤ i → ∃ I : Finset ℕ, I.card = q ∧ Row c n i j A θ I := by
  induction q generalizing K with
  | zero =>
    refine ⟨1,1,le_rfl,one_pos,?_⟩
    intro c n i j _ _ _ _ _ _
    exact ⟨∅,rfl,by constructor <;> simp⟩
  | succ q ih =>
    obtain ⟨T,δ,θ,A,N,t,d,e,a,F⟩ := family b v w
    obtain ⟨D,τ,u,p,G⟩ := ih a
    refine ⟨A*D,min θ τ,one_le_mul_of_one_le_of_one_le a u,lt_min e p,?_⟩
    intro c n i j s h y L z l
    rw [Nat.succ_mul] at l
    obtain ⟨R,I,x,_,_,W⟩ := F s h y
    obtain ⟨m,⟨f,V,Y,_,Q⟩,_⟩ := W.assigned i L z
    obtain ⟨k,o,_,_⟩ := W.selected m f
    obtain ⟨r,q₀,H⟩ := Q.resolve_left (by omega)
    obtain ⟨J,J₀,U⟩ := G s h y (by omega : r ≤ n) (H.radius a) (by omega)
    have X : ‖critical n c‖ ≤ R :=
      (le_mul_of_one_le_left (norm_nonneg _) (w.trans t.le)).trans x
    obtain ⟨P,M⟩ := U.step a u q₀ k o Y X d V H
    exact ⟨_,P.trans (by rw [J₀]),M⟩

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
