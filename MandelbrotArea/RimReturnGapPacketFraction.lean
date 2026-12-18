module

public import MandelbrotArea.RimReturnGapPacketHalf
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
# Weak visits near the critical image in every initial time fraction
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

public theorem fraction (q : ℕ) (t : 1 ≤ T) (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k n : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → 0 < n → n ≤ k+1 →
      ‖dyn c n‖ ≤ θ → dist (critical n c) c ≤ T*L^2 →
      ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ q*j ≤ n ∧ ‖dyn c j‖ ≤ ε ∧
        separation c L j n ≤ ε*L^2 := by
  induction q generalizing ε T with
  | zero =>
    exact ⟨ε,p,fun _ _ a _ b _ ↦ ⟨_,a,le_rfl,by simp,b,by rw [diagonal];positivity⟩⟩
  | succ q ih =>
    obtain ⟨d,a,F⟩ := ih (show 1 ≤ T+ε by linarith only [t,p]) (half_pos p)
    obtain ⟨θ,r,G⟩ := half t (show 0 < min d (ε/2) by positivity)
    refine ⟨θ,r,?_⟩
    intro c k n L B S u b h x
    obtain ⟨i,v,l,y,z⟩ := G B S u b h x
    have e := z.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    have w : dist (critical i c) c ≤ (T+ε)*L^2 := by
      linarith only [first_le.trans e,x,dist_triangle (critical i c) (critical n c) c,
        mul_le_mul_of_nonneg_right p.le (sq_nonneg L)]
    obtain ⟨j,o,m,D,A,V⟩ := F B S v (by omega) (y.trans (min_le_left _ _)) w
    exact ⟨j,o,by omega,by rw [Nat.succ_mul];omega,
      A.trans (half_le_self p.le),
      by linarith only [V,e,triangle B.pos c j i n]⟩

public theorem shielded (q : ℕ) (b : 1 ≤ B) (a : 1 ≤ T) (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k n : ℕ}, InfiniteReturns c → Shielded c k B →
      n ≤ k → ‖dyn c (n+1)‖ ≤ θ → ‖critical n c‖ ≤ T*‖critical k c‖ →
      ∃ j : ℕ, j ≤ n ∧ q*(j+1) ≤ n+1 ∧ ‖dyn c (j+1)‖ ≤ ε ∧
        dist (critical j c) (critical n c) ≤ ε*‖critical k c‖ ∧
        dist (critical (j+1) c) (critical (n+1) c) ≤ ε*‖critical k c‖^2 := by
  obtain ⟨d,r,e,H⟩ := base b
  obtain ⟨θ,v,F⟩ := fraction q (one_le_pow₀ (show 1 ≤ T/d from (one_le_div r).mpr (e.trans a))
    (n:=2)) p
  refine ⟨θ,v,?_⟩
  intro c k n s h u y z
  have w : dist (critical (n+1) c) c ≤ (T/d)^2*(d*‖critical k c‖)^2 := by
    rw [square_distance,← mul_pow,← mul_assoc,div_mul_cancel₀ _ r.ne']
    exact pow_le_pow_left₀ (norm_nonneg _) z 2
  obtain ⟨j,o,l,m,x,D⟩ := F (H s.exceptional_mem.2 h) s (Nat.succ_pos _) (Nat.succ_le_succ u) y w
  refine ⟨j-1,by omega,by rwa [Nat.sub_add_cancel o],by rwa [Nat.sub_add_cancel o],?_⟩
  rw [Nat.sub_add_cancel o]
  have X := second_le.trans D
  rw [show n.succ-1=n by omega] at X
  constructor
  · apply le_of_mul_le_mul_left _ (H s.exceptional_mem.2 h).pos
    linarith only [X,mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (norm_nonneg (critical k c)) e) (show 0 ≤ ε*(d*‖critical k c‖) by positivity)]
  exact (first_le.trans D).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (mul_le_of_le_one_left (norm_nonneg _) e) 2) p.le)

end Packet

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
