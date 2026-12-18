module

public import MandelbrotArea.RimReturnGapSweepHole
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
# Forward disks inside short univalent inverse branches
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

namespace Packet
variable {i₀ j₀ : ℕ}

public structure Forward (c : ℂ) (m i : ℕ) (R : ℝ) : Prop where
  time : m ≤ i
  injective : InjOn ((quad c)^[i-m]) (ball (critical m c) (R/64))
  norm : ∀ z ∈ ball (critical m c) (R/64), dist ((quad c)^[i-m] z) (critical i c) < R
  slope : 1 ≤ 16*‖deriv ((quad c)^[i-m]) (critical m c)‖

public lemma forward (s : InfiniteReturns c) (l : m ≤ i)
    (y : Backward.Inverse c (critical i c) (critical m c) (i-m) R)
    (d : ‖dyn c i‖ ≤ 16*‖dyn c m‖)
    (e : ‖dyn c m‖ ≤ 16*‖dyn c i‖) : Forward c m i R := by
  obtain ⟨g,H,b⟩ := y
  have p := norm_pos_iff.mpr (no_short s m).nonzero
  rw [Visits.chain_rule l,norm_mul] at d e
  have A : ‖mulAt c (critical m c) (i-m)‖ ≤ 16 :=
    le_of_mul_le_mul_right d p
  have B := H.slope origin
  rw [b] at B
  have U : ball (critical m c) (R/64) ⊆ g '' Renorm.disk := by
    rw [← b]
    intro z w
    exact koebe_quarter' H.ana H.inj (mem_ball.mpr
      (by linarith only [mem_ball.mp w,B,mul_le_mul_of_nonneg_right A (norm_nonneg (deriv g 0))]))
  refine ⟨l,?_,?_,?_⟩
  · intro x a y b q
    obtain ⟨v,o,rfl⟩ := U a
    obtain ⟨w,t,rfl⟩ := U b
    rw [H.solves _ o,H.solves _ t,add_right_inj] at q
    exact congrArg g (mul_left_cancel₀ (by exact_mod_cast H.pos.ne') q)
  · intro z w
    obtain ⟨v,o,rfl⟩ := U w
    exact mem_ball.mp (coord_at H o).1
  rw [(state _ _ _).2.deriv]
  change 1 ≤ 16*‖mulAt c (critical m c) (i-m)‖
  apply le_of_mul_le_mul_right _ p
  rw [one_mul,mul_assoc]
  exact e

end Packet

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
