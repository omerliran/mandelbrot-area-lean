module

public import MandelbrotArea.RimReturnGapExtendBridge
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
# Filling the puncture by the maximum principle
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

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public lemma fill (p : 0 < R) (h : ∀ z ∈ sphere x R, dist ((quad c)^[q] z) z ≤ ε)
    (j : w ∈ closedBall x R) : dist ((quad c)^[q] w) w ≤ ε := by
  have G : Differentiable ℂ (fun z ↦ (quad c)^[q] z-z) :=
    fun z ↦ ((state c z q).2.sub (hasDerivAt_id z)).differentiableAt
  rw [dist_eq_norm]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball G.diffContOnCl _
    (by rw [closure_ball x p.ne']; exact j : w ∈ closure (ball x R))
  intro y a
  rw [← dist_eq_norm]
  exact h _ (frontier_ball_subset_sphere a)

/-- A uniform error, chosen sufficiently small on any initial disk,
propagates to a fixed larger disk unless there is an earlier critical
value with small derivative. -/
public theorem expand (d : 0 < δ) (u : δ ≤ 1) (t : 0 < β) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧
      ∀ {c x : ℂ} {n k q : ℕ} {L η : ℝ}, Guided c n k L η →
        q ≤ k+1 → Free c x q L δ → Disk c x q L β θ →
          Disk c x q L (δ/16384) ε := by
  let α := min (β/4096) (δ/1073741824)
  have a : 0 < α := by unfold α; positivity
  have b : α ≤ β/4096 := min_le_left _ _
  have h : α ≤ δ/1073741824 := min_le_right _ _
  obtain ⟨ν,v,l,H⟩ := travel (δ:=δ) a (by linarith only [h,u]) (by linarith only [h,d]) e
  let θ := min α ν
  have r : 0 < θ := by unfold θ; positivity
  have w : θ ≤ ν := min_le_right _ _
  have f : θ ≤ α := min_le_left _ _
  refine ⟨θ,r,w.trans l,?_⟩
  intro c x n k q L η g J O X
  have p := g.pos
  have P := mul_pos d (sq_pos_of_pos p)
  have i := mul_pos a (sq_pos_of_pos p)
  have A := mul_le_mul_of_nonneg_right b (sq_nonneg L)
  have B := mul_le_mul_of_nonneg_right h (sq_nonneg L)
  have F := mul_le_mul_of_nonneg_right f (sq_nonneg L)
  obtain ⟨y,Y⟩ := one g O J
  obtain ⟨R,G,z,Z,S,K,U,V,M,N⟩ := bridge x y
    (show 0 < 2048*(α*L^2) by positivity) (R:=δ*L^2/8192)
    (by linarith only [B,P])
  have D := mem_sphere.mp Z
  have Q : Attached c x z q L δ := by
    refine ⟨closedBall x (2048*(α*L^2)),(convex_closedBall _ _).isPreconnected,
      mem_closedBall_self (by positivity),mem_closedBall.mpr D.le,?_⟩
    intro j l
    have k := mem_closedBall.mp l
    have T := X j (mem_closedBall.mpr (by linarith only [k,A,i]))
    linarith only [T,k,F,B,P,dist_triangle ((quad c)^[q] j) j x]
  have W : Disk c z q L α ν := by
    intro j l
    have k := mem_closedBall.mp l
    apply (X j (mem_closedBall.mpr ?_)).trans (mul_le_mul_of_nonneg_right w (sq_nonneg L))
    linarith only [A,k,i,D,dist_triangle j z x]
  intro j m
  apply fill (x:=x) (R:=R) (by linarith only [P,G]) _
    (mem_closedBall.mpr (by linarith only [G,mem_closedBall.mp m]))
  exact fun _ o ↦ (H p Y Q M N K U (V o) W).center a

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
