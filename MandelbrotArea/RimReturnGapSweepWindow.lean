module

public import MandelbrotArea.RimReturnGapSweepSplit
public import MandelbrotArea.RimReturnGapPacketFraction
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
# A strong short prefix and weak complementary suffix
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

public theorem weak_split (b : 1 ≤ B) :
    ∃ T δ : ℝ, 1 ≤ T ∧ 0 < δ ∧ ∀ q : ℕ, ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B → ‖dyn c (n+1)‖ ≤ θ →
        ∃ m : ℕ, q*(m+1) ≤ n+1 ∧ ∃ i, Split c n m i T δ := by
  obtain ⟨T,δ,t,d,H⟩ := split b (show (1:ℝ) ≤ 2 by norm_num)
  refine ⟨T,δ,t,d,?_⟩
  intro q
  obtain ⟨θ,r,F⟩ := Packet.shielded (q+2) b le_rfl one_pos
  refine ⟨θ,r,?_⟩
  intro c n s h u
  obtain ⟨j,_,l,_,y,_⟩ := F s h le_rfl u (by rw [one_mul])
  rw [Nat.add_mul] at l
  have G := dist_triangle (critical j c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at G
  obtain ⟨m,k,i,S⟩ := H s h (show j < n by omega) (by linarith only [G,y])
  exact ⟨m,(Nat.mul_le_mul_left q (Nat.succ_le_succ k)).trans ((Nat.le_add_right _ _).trans l),i,S⟩

public theorem fixed_gain (b : 1 ≤ B) (q : ℕ) (p : 0 < ε) (v : 0 < k) :
    ∃ T δ : ℝ, 1 ≤ T ∧ 0 < δ ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c → ∀ᶠ n in atTop,
        Shielded c n B → (1+ε)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ m : ℕ, q*(m+1) ≤ n+1 ∧ ∃ i, Split c n m i T δ := by
  obtain ⟨C,a,H⟩ := Subperiod.witness q b p v
  obtain ⟨T,δ,t,d,F⟩ := split b a
  refine ⟨T,δ,t,d,?_⟩
  intro c s f
  filter_upwards [H s.exceptional_mem.2 f] with n W
  intro h z
  obtain ⟨j,l,u,x,_⟩ := W h z
  obtain ⟨m,k,i,S⟩ := F s h u x
  exact ⟨m,(Nat.mul_le_mul_left q (Nat.succ_le_succ k)).trans l,i,S⟩

public theorem split_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (q : ℕ)
    (p : 0 < ε) (v : 0 < k)
    (h : ∀ T : ℝ, 1 ≤ T → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ n in atTop, Shielded c n B ∧ (1+ε)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
        ∀ m : ℕ, q*(m+1) ≤ n+1 → ∀ i : ℕ, ¬Split c n m i T δ) : Ample c := by
  by_contra f
  obtain ⟨T,δ,t,d,H⟩ := fixed_gain b q p v
  obtain ⟨_,⟨w,g,x⟩,a⟩ := ((h T t δ d).and_eventually (H s f)).exists
  obtain ⟨m,l,i,z⟩ := a w g
  exact x m l i z

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
