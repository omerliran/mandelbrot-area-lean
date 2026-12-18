module

public import MandelbrotArea.RimReturnGapPowerArcChain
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
# A cubically early contact or a chain of critical values at the same scale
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

@[expose] public def Cross (c : ℂ) (n m : ℕ) (β δ : ℝ) :=
  ClusterPath.Crosses (marks c (critical (n+1) c) m ‖critical n c‖ β) c
    ((1-β/4)*‖critical n c‖^2) ((1+β/4)*‖critical n c‖^2) (δ*‖critical n c‖^2)

public theorem terminal (a : 0 < α) (u : α ≤ 1)
    (y : 400000000*β ≤ α) (d : 0 < δ) (v : 4*δ ≤ β) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ} {R : ℝ}, InfiniteReturns c →
      2*α*‖critical n c‖ ≤ R → m ≤ n →
      Backward.Inverse c (critical n c) (critical (n-m) c) m R →
      ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ≤ θ*((m:ℝ)+1)^3 → Cross c n m β δ := by
  obtain ⟨ε,e,W⟩ := chain (by linarith only [y,u] : β ≤ 1) d v
  obtain ⟨θ,h,Y⟩ := Flat.terminal e
  refine ⟨θ*α,mul_pos h a,?_⟩
  intro c n m R s l o f w
  obtain ⟨q,j,k,H⟩ := Y s a u l o f w
  have z := norm_pos_iff.mpr (s.no_center n)
  apply W z j (Nat.le_of_lt_succ k) (square_distance c n)
  intro w t
  have P := H w (mem_closedBall.mpr
    (by linarith only [mem_closedBall.mp t,mul_le_mul_of_nonneg_right y (sq_nonneg ‖critical n c‖)]))
  linarith only [P,mul_le_mul_of_nonneg_right u
    (show 0 ≤ ε*‖critical n c‖^2 by positivity),show 0 ≤ ε*‖critical n c‖^2 by positivity]

public theorem alternative (e : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → 4*δ ≤ β →
      ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ} {R : ℝ}, InfiniteReturns c →
        ε*‖critical n c‖ ≤ R → m ≤ n →
        ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ≤ θ*((m:ℝ)+1)^3 →
        (∃ j < m, ∃ g v, Hit c n j R g v) ∨ Cross c n m β δ := by
  let α := min 1 (ε/2)
  have a : 0 < α := by unfold α; positivity
  have u : α ≤ 1 := min_le_left _ _
  have k : 2*α ≤ ε := by linarith only [show α ≤ ε/2 from min_le_right _ _]
  let β := α/400000000
  have p : 0 < β := by unfold β; positivity
  have y : 400000000*β ≤ α := by unfold β; linarith
  refine ⟨β,p,by linarith only [p,y,u],?_⟩
  intro δ d v
  obtain ⟨θ,h,Y⟩ := terminal a u y d v
  refine ⟨θ,h,?_⟩
  intro c n m R s r l w
  have z := norm_pos_iff.mpr (s.no_center n)
  by_cases f : Backward.Inverse c (critical n c) (critical (n-m) c) m R
  · exact Or.inr (Y s ((mul_le_mul_of_nonneg_right k z.le).trans r) l f w)
  exact Or.inl (ContactsAtScale.first ((mul_pos e z).trans_le r) l f)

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
