module

public import MandelbrotArea.RimReturnGapBranchesPrevious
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
# No inverse branches through a fixed time fraction at a weak visit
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

public theorem short (q : ℕ) (t : 1 ≤ T) (p : 0 < α) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {k m n : ℕ} {L R : ℝ} {g : ℂ → ℂ},
      Base c k L → InfiniteReturns c → Expansion.Pullback c x m R g → Carried c g m n →
      0 < n → n ≤ k+1 → ‖dyn c n‖ ≤ θ → dist (critical n c) c ≤ T*L^2 →
      dist (critical n c) x + α*L^2 < R → q*m < n := by
  induction q generalizing T α with
  | zero => exact ⟨1,one_pos,fun _ _ _ _ h _ _ _ _ ↦ by simpa using h⟩
  | succ q ih =>
    obtain ⟨d,a,F⟩ := ih (show 1 ≤ T+1 by linarith only [t]) (half_pos p)
    let ρ := min (min (1/2) d) (α/8)
    have r : 0 < ρ := by unfold ρ;positivity
    have w : ρ ≤ α/8 := min_le_right _ _
    have v : ρ ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
    have e : ρ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨θ,o,G⟩ := previous t r (by linarith only [v])
    refine ⟨θ,o,?_⟩
    intro c x k m n L R g B S H Q u b z y f
    have V := mul_le_mul_of_nonneg_right w (sq_nonneg L)
    have P := mul_pos p (sq_pos_of_pos B.pos)
    obtain ⟨i,W,h,l,Y,A⟩ := G B S H Q u b z y (by linarith only [V,P,f])
    have Z : dist (critical i c) c ≤ (T+1)*L^2 := by
      linarith only [A,y,dist_triangle (critical i c) (critical n c) c,
        mul_le_mul_of_nonneg_right v (sq_nonneg L),sq_nonneg L]
    have I := F B S H W h (by omega) (Y.trans e) Z
      (by linarith only [A,f,V,P,dist_triangle (critical i c) (critical n c) x])
    rw [Nat.succ_mul]
    omega

public theorem inverse (q : ℕ) (t : 1 ≤ T) (p : 0 < α) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k m n : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → 0 < n → n ≤ k+1 →
      ‖dyn c n‖ ≤ θ → dist (critical n c) c ≤ T*L^2 → m ≤ n →
      Backward.Inverse c (critical n c) (critical (n-m) c) m (α*L^2) → q*m < n := by
  obtain ⟨θ,a,H⟩ := short q t (half_pos p)
  refine ⟨θ,a,?_⟩
  rintro c k m n L B S u b z y l ⟨g,G,E⟩
  exact H B S G ⟨l,0,origin,E⟩ u b z y
    (by rw [dist_self];linarith only [mul_pos p (sq_pos_of_pos B.pos)])

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
