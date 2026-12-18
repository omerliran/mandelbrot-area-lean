module

public import MandelbrotArea.RimReturnGapNearCount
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
# Counting the periodic points recovered from one inverse radius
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

namespace NearlyNeutral
variable {N : ℕ}

public theorem track (η : ℝ) (t : 1 ≤ T) (p : 0 < α) (w : α ≤ 1) (e : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ {c x : ℂ} {i k m : ℕ} {L κ : ℝ}, Base c k L → InfiniteReturns c →
      dist x c ≤ T*L^2 → Balanced c k i m L (T+1) κ d α → dist (critical m c) x ≤ d*L^2 →
      ∃ z : ℂ, Tracked c k L (T+2) κ (α/16) (i-m,z) ∧ Cycle c z (i-m) ε ∧
        dist z x < ε*L^2 ∧ ∀ n, Guided c n k L η → dist (mulAt c z (i-m)) 1 < ε := by
  let σ := min (ε/2) (α/1024)
  have p₀ : 0 < σ := by unfold σ;positivity
  have l : σ ≤ ε/2 := min_le_left _ _
  have r : σ ≤ α/1024 := min_le_right _ _
  have W : σ ≤ ε := by linarith only [l,e]
  obtain ⟨ν,a,s,F⟩ := close η t p w p₀
  let σ₀ := min σ (1/(8*(T+1)))
  have t₀ := one_pos.trans_le t
  have E : 0 < σ₀ := by unfold σ₀;positivity
  have L₀ : σ₀ ≤ σ := min_le_left _ _
  have B₀ : σ₀ ≤ 1/(8*(T+1)) := min_le_right _ _
  have D : 0 < min ν σ₀ := lt_min a E
  refine ⟨min ν σ₀,D,(min_le_left _ _).trans s,?_⟩
  intro c x i k m L κ B S u Y X
  have P := B.pos
  have I := Y.stop
  have J := Y.bound
  have U := Y.start
  have C := Y.mono (show min ν σ₀ ≤ ν from min_le_left _ _)
  have A := X.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans L₀) (sq_nonneg _))
  obtain ⟨z,Z,Q,H⟩ := F B S C (x:=critical m c) (by rw [dist_self];positivity)
  have R := mul_le_mul_of_nonneg_right r (sq_nonneg L)
  refine ⟨z,⟨Y.label,Z.returns,critical m c,?_,?_,?_,?_⟩,
    ⟨Z.pos,Z.returns,Z.repels,Z.close.trans_le (add_le_add le_rfl W)⟩,?_,
    fun n g ↦ (H n g).trans_le W⟩
  · nth_rw 1 [← Nat.sub_add_cancel U]
    rw [square_distance]
    exact pow_le_pow_left₀ P.le (B.earlier (m-1) (by omega)) _
  · linarith only [dist_triangle (critical m c) x c,A,u,R,
      mul_le_mul_of_nonneg_right w (sq_nonneg L),sq_nonneg L]
  · have g := (C.ratio S).1
    intro y j
    have V : dist y (critical m c) < α*L^2/8 := by
      linarith only [mem_closedBall.mp j,mul_pos p (sq_pos_of_pos P)]
    have K := (Rotor.range C.inverse (by linarith only [g,s]) V).1
    have M := Y.low.trans (min_le_right _ _)
    have G := Y.move.trans (mul_le_mul (mul_le_mul_of_nonneg_left M
      (by norm_num : (0:ℝ) ≤ 8)) Y.point dist_nonneg (by positivity))
    change dist ((quad c)^[i-m] y) y ≤ _
    linarith only [K,G,V,
      dist_triangle_right ((quad c)^[i-m] y) y (critical i c),
      dist_triangle y (critical m c) (critical i c),
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp B₀) (sq_nonneg L),
      mul_le_mul_of_nonneg_right w (sq_nonneg L),sq_nonneg L]
  · linarith only [Q,R]
  linarith only [dist_triangle z (critical m c) x,Q,A,
    mul_le_mul_of_nonneg_right l (sq_nonneg L)]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
