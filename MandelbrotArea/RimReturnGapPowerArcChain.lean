module

public import MandelbrotArea.RimReturnGapPowerArcHull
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
# A chain of earlier critical values away from the terminal region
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

namespace Arc
open MandelbrotArea.Periods.Surgery.WideFlat
variable {N : ℕ}

@[expose] public def marks (c x : ℂ) (m : ℕ) (L β : ℝ) : Set ℂ :=
  {z | ∃ i < m, critical i c = z ∧ β/4*L^2 ≤ dist z x}

public theorem chain (b : β ≤ 1) (d : 0 < δ) (v : 4*δ ≤ β) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {q m : ℕ} {L : ℝ},
      0 < L → 0 < q → q ≤ m → dist x c = L^2 → Disk c x q L β θ →
      ClusterPath.Crosses (marks c x m L β) c ((1-β/4)*L^2) ((1+β/4)*L^2) (δ*L^2) := by
  let α := δ/8192
  have a : 0 < α := by unfold α; positivity
  have A : 8192*α = δ := by unfold α; ring
  obtain ⟨θ,e,H⟩ := hull (β:=β) 3 a (by linarith only [A,v,b,d]) (by linarith only [A,v,d])
  refine ⟨θ,e,?_⟩
  intro c x q m L h o l w D
  rw [show (1+β/4)*L^2 = 2*L^2-(1-β/4)*L^2 by ring]
  have G := mul_le_mul_of_nonneg_right v (sq_nonneg L)
  have Z := congrArg (fun t : ℝ ↦ t*L^2) A
  apply ClusterPath.far (mul_pos d (sq_pos_of_pos h))
    (mul_nonneg (by linarith only [b]) (sq_nonneg L)) (by linarith only [G]) w
  · rintro z ⟨_,_,_,r⟩
    linarith only [r]
  intro S _ U y J K
  apply H h o D U y J
  intro z r B i g
  rcases le_total (β/4*L^2) (dist (critical i c) x) with k|k
  · have Y := K z r (critical i c) ⟨i,g.trans_le l,rfl,k⟩
    rw [dist_comm] at Y
    linarith only [Y,Z]
  linarith only [B,k,dist_triangle z (critical i c) x,dist_comm z (critical i c),Z,G,
    mul_pos d (sq_pos_of_pos h)]

end Arc

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
