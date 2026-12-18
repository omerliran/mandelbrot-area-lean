module

public import MandelbrotArea.RimReturnGapPacketRecord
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
# Each sufficiently weak visit forces a nearby weak visit before half of its time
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

public theorem half (t : 1 ≤ T) (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k n : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → 0 < n → n ≤ k+1 →
      ‖dyn c n‖ ≤ θ → dist (critical n c) c ≤ T*L^2 →
      ∃ j : ℕ, 0 < j ∧ 2*j ≤ n ∧ ‖dyn c j‖ ≤ ε ∧
        separation c L j n ≤ ε*L^2 := by
  let δ := min 1 ε/128
  have r : 0 < δ := by unfold δ;positivity
  have w : 128*δ ≤ 1 := by unfold δ;linarith only [min_le_left (1:ℝ) ε]
  have e : 128*δ ≤ ε := by unfold δ;linarith only [min_le_right (1:ℝ) ε]
  obtain ⟨M,H⟩ := count (show 1 ≤ T+1 by linarith only [t]) r (by linarith only [w])
  obtain ⟨θ,q,W⟩ := cluster M t (show 0 < δ/4 by positivity) (by linarith only [w])
  refine ⟨θ,q,?_⟩
  intro c k n L B S u b z x
  have v := B.pos
  obtain ⟨a,l,y,I,J,K⟩ := W B S b u z x
  by_contra! U
  have Q (i) (o : i ∈ I) : n < 2*i := by
    obtain ⟨h,_,_,d,R⟩ := K i o
    by_contra! j
    linarith only [U i h j (by linarith only [d,e,r]),R,
      mul_le_mul_of_nonneg_right e (sq_nonneg L),mul_pos r (sq_pos_of_pos v)]
  have Y (i) (o : i ∈ I) (j) (g : i ≤ j) (h : j ≤ a)
      (d : separation c L j n ≤ δ/4*L^2) :
      Backward.Inverse c (critical j c) (critical i c) (j-i) (δ*L^2) := by
    have P := Q i o
    have X := (K i o).1
    rcases g.eq_or_lt with rfl|g'
    · rw [Nat.sub_self]
      exact Backward.trivial_inverse _ (by positivity)
    by_contra f
    obtain ⟨m,F,j',D,V⟩ := blocked B (by positivity)
      (mul_le_of_le_one_left (sq_nonneg L) (by linarith only [w])) (h.trans (l.trans b)) X g' f
    have G : ‖dyn c m‖ < 64*δ := by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg L)
      linarith only [V]
    linarith only [U m F (by omega) (by linarith only [G,e,r]),
      triangle v c m j n,D,d,
      mul_le_mul_of_nonneg_right e (sq_nonneg L),mul_pos r (sq_pos_of_pos v)]
  have Z (i) (o : i ∈ I) : ‖dyn c i‖ ≤ 8*‖dyn c a‖ := by
    rcases (K i o).2.1.eq_or_lt with rfl|g
    · linarith only [norm_nonneg (dyn c i)]
    have D := inverse_ratio (no_short S a) (Y i o a g.le le_rfl y) g one_pos le_rfl
      (by rw [one_pow,one_mul];linarith only [dist_triangle_right (critical i c) (critical a c) (critical n c),
        first_le.trans (K i o).2.2.2.2,first_le.trans y,mul_pos r (sq_pos_of_pos v)])
    linarith only [D]
  obtain ⟨m,o,A⟩ := Finset.exists_min_image I id (Finset.card_pos.mp (Nat.zero_lt_of_lt J))
  apply J.not_ge
  apply H B S (K m o).1
  intro i j
  obtain ⟨_,E,D,_,P⟩ := K i j
  refine ⟨E.trans (l.trans b),?_,forward S (A i j) (Y m o i (A i j) E P) ?_ ?_⟩
  · linarith only [x,dist_triangle (critical i c) (critical n c) c,first_le.trans P,
      mul_le_mul_of_nonneg_right w (sq_nonneg L),sq_nonneg L]
  · linarith only [Z i j,(K m o).2.2.1]
  linarith only [Z m o,D]

end Packet

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
