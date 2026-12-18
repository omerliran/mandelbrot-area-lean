module

public import MandelbrotArea.RimReturnGapBranchesCluster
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
# Moving back by the full depth of a fixed inverse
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

public theorem previous (t : 1 ≤ T) (r : 0 < ρ) (v : 2*ρ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {k m n : ℕ} {L R : ℝ} {g : ℂ → ℂ},
      Base c k L → InfiniteReturns c → Expansion.Pullback c x m R g → Carried c g m n →
      0 < n → n ≤ k+1 → ‖dyn c n‖ ≤ θ → dist (critical n c) c ≤ T*L^2 →
      dist (critical n c) x + 4*ρ*L^2 < R →
      ∃ i : ℕ, Carried c g m i ∧ 0 < i ∧ i+m ≤ n ∧ ‖dyn c i‖ ≤ ρ ∧
        dist (critical i c) (critical n c) ≤ ρ*L^2 := by
  obtain ⟨M,H⟩ := Packet.count (show 1 ≤ T+1 by linarith only [t]) (show 0 < 2*ρ by positivity) v
  obtain ⟨θ,q,W⟩ := cluster M t r (by linarith only [v])
  refine ⟨θ,q,?_⟩
  intro c x k m n L R g B S G Y u b z x' f
  have p := B.pos
  have K₀ := mul_pos r (sq_pos_of_pos p)
  obtain ⟨a,l,o,y,I,J,K⟩ := W S G Y p u z x' (by linarith only [f,K₀])
  by_contra! U
  have Q (i) (h : i ∈ I) : n < i+m := by
    obtain ⟨e,j,_,_,d,E⟩ := K i h
    by_contra! w
    exact E.not_gt (U i e j w d)
  have P (j) (d : dist (critical j c) (critical n c) ≤ ρ*L^2) :
      dist (critical j c) x+2*ρ*L^2 ≤ R := by
    linarith only [dist_triangle (critical j c) (critical n c) x,d,f,K₀]
  have Z (i) (h : i ∈ I) : ‖dyn c i‖ ≤ 8*‖dyn c a‖ := by
    rcases (K i h).2.2.1.eq_or_lt with rfl|w
    · linarith only [norm_nonneg (dyn c i)]
    have e := Q i h
    have F := o.recenter G (by positivity) (P _ y) w.le (by omega)
    have D := inverse_ratio (no_short S a) F w one_pos le_rfl
      (by rw [one_pow,one_mul];linarith only [dist_triangle_right (critical i c) (critical a c) (critical n c),
        (K i h).2.2.2.2.2,y])
    linarith only [D]
  obtain ⟨j,d,A⟩ := Finset.exists_min_image I id (Finset.card_pos.mp (Nat.zero_lt_of_lt J))
  have e := Q j d
  apply J.not_ge
  apply H B S (K j d).2.1
  intro i h
  obtain ⟨E,_,L',D,_,w⟩ := K i h
  refine ⟨L'.trans (l.trans b),?_,forward S (A i h)
    (E.recenter G (by positivity) (P _ w) (A i h) (by omega)) ?_ ?_⟩
  · linarith only [x',dist_triangle (critical i c) (critical n c) c,w,
      mul_le_mul_of_nonneg_right v (sq_nonneg L),sq_nonneg L]
  · linarith only [Z i h,(K j d).2.2.2.1]
  linarith only [Z j d,D]

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
