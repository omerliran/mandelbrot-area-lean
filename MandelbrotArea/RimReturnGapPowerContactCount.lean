module

public import MandelbrotArea.RimReturnGapPowerContactSheets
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
# A uniform visit count on every inverse meeting the critical value inside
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

public theorem count (d : 0 < δ) :
    ∃ N : ℕ, ∀ {c : ℂ} {n m l : ℕ} {R : ℝ} {g : ℂ → ℂ}
       {ι : Type} [Fintype ι] {t : ι → ℕ}, InfiniteReturns c → Protected c n m R δ g →
       Injective t →
       (∀ i, l ≤ t i ∧ t i-l ≤ m ∧ Site c g m (t i) ∧
          ‖dyn c (t i)‖ ≤ 64*‖dyn c l‖ ∧ ‖dyn c l‖ ≤ 64*‖dyn c (t i)‖) →
       Fintype.card ι ≤ N := by
  let β := min (1/4) (δ/2)
  have p : 0 < β := by unfold β; positivity
  have o : 1/2 < 1-β := by linarith only [show β ≤ 1/4 from min_le_left _ _]
  have r : 1-β ≤ 1 := by linarith only [p]
  obtain ⟨N,B⟩ := finite p (by linarith only [o]) (show 0 < β^2/65536 by positivity)
  refine ⟨N,?_⟩
  intro c n m l R g ι _ t s h q U
  have w : 1-δ < 1-β := by linarith only [d,show β ≤ δ/2 from min_le_right _ _]
  let F := fun i ↦ sheet c g m l (t i)
  have A (i) : Mark (F i) (critical l c) R := by
    obtain ⟨u,y,k,e,b⟩ := U i
    exact marked s h.chart u y k e b
  by_contra! z
  obtain ⟨i,j,u,G⟩ := B z h.chart.pos A
  have W (i j) (b : t i < t j)
      (b₀ : ∀ x ∈ closedBall (0:ℂ) (1-β), dist (F j x) (F i x) ≤ β^2/65536*R) :
      False := by
    rcases h.obstruction with ⟨v,H,y⟩|Z
    · apply separated H (by linarith only [w,y] : ‖v‖ < 1-β) o r (U i).1 b
        (U j).2.1 (U i).2.2.1 (U j).2.2.1
      intro x k
      exact (A i).image p h.chart.pos (ball_subset_closedBall k) (b₀ x (ball_subset_closedBall k))
    apply zero_excludes h Z w r (U i).1 b (U j).2.1
    intro x k
    exact (A j).image p h.chart.pos (ball_subset_closedBall k)
      (by rw [dist_comm];exact b₀ x (ball_subset_closedBall k))
  rcases lt_or_gt_of_ne (show t i ≠ t j from fun e ↦ u (q e)) with l|l
  · exact W i j l (fun x m ↦ by rw [dist_comm];exact G x m)
  exact W j i l G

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
