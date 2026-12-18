module

public import MandelbrotArea.RimReturnGapPacketForward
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
# Only boundedly many returns through a common disk with comparable derivatives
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

public theorem separate (t : 1 ≤ T) (d : 0 < δ) (e : δ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k m i j : ℕ} {L : ℝ}, Base c k L →
      InfiniteReturns c → 0 < m → i < j → j ≤ k+1 → dist (critical i c) c ≤ T*L^2 →
      Forward c m i (δ*L^2) →
      ¬ (∀ z ∈ closedBall (critical m c) (2*(δ*L^2/8192)),
          dist ((quad c)^[i-m] z) ((quad c)^[j-m] z) ≤ θ*L^2) := by
  obtain ⟨θ,p,F⟩ := no_disk t (show 0 < δ/32768 by positivity) (by linarith only [e])
  refine ⟨θ,p,?_⟩
  intro c k m i j L H S v l u x A W
  have r := H.pos
  have a := A.time
  have b : 0 < i := v.trans_le a
  have X : L^2 ≤ dist (critical i c) c := by
    rw [← Nat.sub_add_cancel b,square_distance]
    exact pow_le_pow_left₀ r.le (H.earlier _ (by omega)) 2
  apply F H S (Nat.sub_pos_of_lt l) (by omega) X x
  intro y o
  have G : y ∈ ball ((quad c)^[i-m] (critical m c))
      ((δ*L^2/8192)*‖deriv ((quad c)^[i-m]) (critical m c)‖/4) := by
    have J : (quad c)^[i-m] (critical m c) = critical i c := by
      rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel a,← critical_eq]
    rw [mem_ball,J]
    linarith only [mem_closedBall.mp o,mul_le_mul_of_nonneg_left A.slope
      (show 0 ≤ δ*L^2 by positivity),mul_pos d (sq_pos_of_pos r)]
  obtain ⟨z,w,rfl⟩ := koebe_quarter' ((iterate_entire c (i-m)).mono (subset_univ _))
    (A.injective.mono (ball_subset_ball (by linarith only [show 0 ≤ δ*L^2 by positivity]))) G
  rw [← iterate_add_apply,show j-i+(i-m)=j-m by omega,dist_comm]
  exact W z (mem_closedBall.mpr (by linarith only [mem_ball.mp w,show 0 ≤ δ*L^2 by positivity]))

public theorem count (t : 1 ≤ T) (d : 0 < δ) (e : δ ≤ 1) :
    ∃ M : ℕ, ∀ {c : ℂ} {k m : ℕ} {L : ℝ} {I : Finset ℕ}, Base c k L →
      InfiniteReturns c → 0 < m →
      (∀ i ∈ I, i ≤ k+1 ∧ dist (critical i c) c ≤ T*L^2 ∧ Forward c m i (δ*L^2)) →
      I.card ≤ M := by
  obtain ⟨θ,p,W⟩ := separate t d e
  obtain ⟨M,V⟩ := compact (show 0 < θ/T by positivity)
  refine ⟨M,?_⟩
  intro c k m L I H S o E
  have P := H.pos
  by_contra! G
  let f := fun i : I ↦ (quad c)^[i.val-m]
  have U (i : I) (z : ℂ) (l : z ∈ closedBall (critical m c) (64*(δ*L^2/8192))) :
      dist (f i z) c ≤ 2*(T*L^2) := by
    have A := (E i i.property).2.2.norm z (mem_ball.mpr
      (by linarith only [mem_closedBall.mp l,mul_pos d (sq_pos_of_pos P)]))
    change dist (f i z) _ < _ at A
    linarith only [A,dist_triangle (f i z) (critical i c) c,(E i i.property).2.1,
      mul_le_mul_of_nonneg_right (e.trans t) (sq_nonneg L)]
  obtain ⟨i,j,a,A⟩ := V (by simpa only [Fintype.card_coe] using G)
    (by positivity) (by positivity) (fun i ↦ iterate_entire _ _) U
  have F (i j : I) (l : i.val < j.val) :
      ¬ (∀ z ∈ closedBall (critical m c) (2*(δ*L^2/8192)), dist (f i z) (f j z) ≤ θ/T*(T*L^2)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact W H S o l (E j j.property).1 (E i i.property).2.1 (E i i.property).2.2
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e ↦ a (Subtype.ext e)) with l|l
  · exact F i j l A
  exact F j i l (fun z r ↦ by rw [dist_comm];exact A z r)

end Packet

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
