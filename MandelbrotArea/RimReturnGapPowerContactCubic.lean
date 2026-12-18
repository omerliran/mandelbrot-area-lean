module

public import MandelbrotArea.RimReturnGapPowerContactBound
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
# Uniform cubic time for all interior contacts without precritical clearance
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

namespace Contact
variable {N : ℕ} {l₁ : ℕ}

public theorem uniform (d : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ} {α R : ℝ} {g : ℂ → ℂ},
      InfiniteReturns c → 0 < α → α ≤ 1 → α*‖critical n c‖ ≤ R →
      Protected c n m R δ g →
      θ*α*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ := by
  obtain ⟨N,Y⟩ := bounded d
  let K := (2*(N:ℝ)+1)*(64*((1:ℝ)+2))
  have u : 1 ≤ K := by unfold K;linarith only [Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨1/(16*10^12*K),by positivity,?_⟩
  intro c n m α R g s p a r h
  let L := ‖critical n c‖
  have b : 0 < L := norm_pos_iff.mpr (s.no_center n)
  have t := h.depth
  obtain ⟨G,H⟩ := lift s h (half_pos p) (by linarith only [a]) (by linarith only [r])
  by_contra! w
  have X : 10^12*K*((n+1:ℕ):ℝ)^3*‖dyn c (n+1)‖ ≤ α/16*((m+1:ℕ):ℝ)^3 := by
    rw [Nat.cast_add_one,Nat.cast_add_one]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at w
    linarith only [w]
  have A : Carried c G (m+1) (n+1) :=
    ⟨by omega,0,origin,by rw [H.start,Nat.succ_sub_succ]⟩
  obtain ⟨l,M⟩ := select b s H.chart (Nat.succ_pos m) A le_rfl u (le_refl (1:ℝ))
    (show 0 < α/16 by positivity) (by linarith only [a])
    (by unfold L;exact le_of_eq (by ring)) (by rw [square_distance,one_mul]) rfl X
  obtain ⟨i,j,Z⟩ := M.exit (Y h H M) le_rfl
  exact M.exclude Z

end Contact

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
