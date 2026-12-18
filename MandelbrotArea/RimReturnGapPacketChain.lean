module

public import MandelbrotArea.RimReturnGapPacketStep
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
# A weak derivative gives arbitrarily long finite chains of near returns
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

public theorem chain (N : ℕ) {T : ℝ} (t : 1 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {k n : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c → n ≤ k+1 →
      0 < n → C*‖dyn c n‖ ≤ 1 → dist (critical n c) c ≤ T*L^2 →
      ∃ I : Finset ℕ, N < I.card ∧ ∀ j ∈ I, 0 < j ∧ j ≤ n ∧
        ‖dyn c j‖ ≤ C*‖dyn c n‖ ∧ separation c L j n ≤ C*‖dyn c n‖*L^2 := by
  induction N generalizing T with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro c k n L _ _ _ p _ _
    refine ⟨{n},by simp,?_⟩
    intro j h
    rw [Finset.mem_singleton.mp h,one_mul,diagonal]
    exact ⟨p,le_rfl,le_rfl,by positivity⟩
  | succ N ih =>
    obtain ⟨C,a,H⟩ := ih (show 1 ≤ 2*T by linarith only [t])
    let A := 16*(T+C)
    have g : 16 ≤ A := by unfold A;linarith only [t,a]
    have o : 8*C ≤ A := by unfold A;linarith only [t,a]
    refine ⟨A,by linarith only [g],?_⟩
    intro c k n L D s f p u v
    have r := (mul_le_mul_of_nonneg_right g (norm_nonneg _)).trans u
    obtain ⟨m,b,l,e,q⟩ := earlier D s f t ((mul_le_mul_of_nonneg_right
      (show 16*T ≤ A by unfold A;linarith only [a]) (norm_nonneg _)).trans u) v
    have z : dist (critical m c) c ≤ 2*T*L^2 := by
      linarith only [first_le.trans q,dist_triangle (critical m c) (critical n c) c,v,
        mul_le_mul_of_nonneg_right r (show 0 ≤ T*L^2 by positivity),
        show 0 ≤ T*L^2 by positivity]
    have x := mul_le_mul_of_nonneg_left e (zero_le_one.trans a)
    have y := mul_le_mul_of_nonneg_right o (norm_nonneg (dyn c n))
    obtain ⟨I,J,K⟩ := H D s (l.le.trans f) b (by linarith only [u,x,y]) z
    have B : n ∉ I := fun h ↦ l.not_ge (K n h).2.1
    refine ⟨insert n I,by rw [Finset.card_insert_of_notMem B];omega,?_⟩
    intro j h
    rcases Finset.mem_insert.mp h with rfl|d
    · rw [diagonal]
      exact ⟨p,le_rfl,le_mul_of_one_le_left (norm_nonneg _) (by linarith only [g]),by positivity⟩
    obtain ⟨r',u',k,w'⟩ := K j d
    refine ⟨r',u'.trans l.le,by linarith only [k,x,y],?_⟩
    unfold A
    linarith only [triangle D.pos c j m n,w',q,
      mul_le_mul_of_nonneg_right x (sq_nonneg L),
      show 0 ≤ (T+C)*‖dyn c n‖*L^2 by positivity]

end Packet

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
