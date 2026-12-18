module

public import MandelbrotArea.RimReturnGapPowerDiaFirst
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
# An early actual encounter inside every disk carrying both marks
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

public theorem encounter (d : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {n : ℕ} {R : ℝ},
      InfiniteReturns c → 0 < R → ‖x‖ ≤ (1-δ)*R → dist (critical n c) x ≤ (1-δ)*R →
      ‖dyn c (n+1)‖ ≤ θ →
      ∃ m < n, θ*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ∧
        critical m c ∈ ball x R ∧ ∃ g, Window c x n m R δ g ∧ c ∈ g '' Renorm.disk := by
  obtain ⟨θ,h,F⟩ := uniform d
  refine ⟨θ,h,?_⟩
  intro c x n R s p a b w
  by_cases G : ∃ g, Window c x n n R δ g
  · obtain ⟨g,U⟩ := G
    have H := F s le_rfl U
    exact False.elim (H.not_ge (by rw [mul_comm θ];gcongr))
  obtain ⟨m,o,g,Y,v,u,E⟩ := first d p a b le_rfl G
  refine ⟨m,o,F s o.le Y,?_,g,Y,v,u,E⟩
  have T := (coord_at Y.chart u).1
  rwa [E,← critical_eq] at T

public theorem middle (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n : ℕ},
      InfiniteReturns c → ‖dyn c (n+1)‖ ≤ θ →
      ∃ m < n, θ*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ∧
        dist (critical m c) (critical n c/2) < (1+ε)*‖critical n c‖/2 ∧
        ‖critical m c‖ < (1+ε/2)*‖critical n c‖ ∧
        ∃ g, Window c (critical n c/2) n m ((1+ε)*‖critical n c‖/2) (ε/(1+ε)) g ∧
          c ∈ g '' Renorm.disk := by
  obtain ⟨θ,p,F⟩ := encounter (show 0 < ε/(1+ε) by positivity)
  refine ⟨θ,p,?_⟩
  intro c n s y
  have a := norm_pos_iff.mpr (s.no_center n)
  have h : ‖critical n c/2‖ ≤ (1-ε/(1+ε))*((1+ε)*‖critical n c‖/2) := by
    rw [norm_div,Complex.norm_two]
    exact le_of_eq (by field_simp;ring)
  have b : dist (critical n c) (critical n c/2) ≤ (1-ε/(1+ε))*((1+ε)*‖critical n c‖/2) := by
    rw [dist_eq_norm,show critical n c-critical n c/2=critical n c/2 by ring]
    exact h
  obtain ⟨m,o,H,U,V⟩ := F s (by positivity) h b y
  refine ⟨m,o,H,mem_ball.mp U,?_,V⟩
  have W := dist_triangle (critical m c) (critical n c/2) 0
  rw [dist_zero_right,dist_zero_right,norm_div,Complex.norm_two] at W
  linarith only [mem_ball.mp U,W]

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
