module

public import MandelbrotArea.RimReturnGapPowerDiaRepeat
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
# Arbitrarily many weak visits carried by one actual branch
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

public theorem same_depth (H : Family c n n 2 R δ θ A I)
    {J : Finset ℕ} (S : Repeated c n n q ε J) (u : ε ≤ 1) (e : ε ≤ θ)
    (l : I.card*N < J.card) :
    ∃ m ∈ I, ∃ g, Window c 0 m m R δ g ∧ ∃ U : Finset ℕ, N < U.card ∧
      Repeated c n n q ε U ∧
      ∀ i ∈ U, Window c 0 i m R δ g ∧
        θ*((m:ℝ)+1)^3 < ((i:ℝ)+1)^3*‖dyn c (i+1)‖ ∧
        ∃ a : ℕ, a+m+1=i ∧ ReturnPair c n i a A := by
  classical
  have Y (i : ℕ) (v : i ∈ J) :
      ∃ m ∈ I, (∀ g, Window c 0 m m R δ g → Window c 0 i m R δ g) ∧
        θ*((m:ℝ)+1)^3 < ((i:ℝ)+1)^3*‖dyn c (i+1)‖ ∧
        ∃ a : ℕ, a+m+1=i ∧ ReturnPair c n i a A := by
    obtain ⟨b,d,w⟩ := S.bound i v
    have G := dist_triangle (critical i c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at G
    have X : ‖critical i c‖ ≤ 2*‖critical n c‖ := by
      linarith only [G,w,mul_le_mul_of_nonneg_right u (norm_nonneg (critical n c))]
    obtain ⟨m,⟨h,_,D,F,T⟩,_⟩ := H.assigned _ b X
    refine ⟨m,h,F,D,T.resolve_left ?_⟩
    rintro rfl
    exact (H.selected _ h).2.1.not_ge (d.trans e)
  choose! f w h using Y
  obtain ⟨m,a,L⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to w l
  obtain ⟨_,_,_,g,V⟩ := H.selected _ a
  refine ⟨m,a,g,V,_,L,⟨?_,?_⟩,?_⟩
  · exact fun i j ↦ S.bound i (Finset.mem_filter.mp j).1
  · exact fun i j k t ↦ S.spaced i (Finset.mem_filter.mp j).1 k (Finset.mem_filter.mp t).1
  intro i z
  obtain ⟨b,r⟩ := Finset.mem_filter.mp z
  have T := h i b
  rw [r] at T
  exact ⟨T.1 g V,T.2⟩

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
