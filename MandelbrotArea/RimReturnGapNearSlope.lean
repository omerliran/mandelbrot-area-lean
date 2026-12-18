module

public import MandelbrotArea.RimReturnGapNearHarnack
public import MandelbrotArea.LevelExpansion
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
# Complex derivative control up to a genuine periodic orbit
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

public lemma slope (r : 0 < R) (h : Backward.Inverse c y x q R)
    (l : ‖mulAt c x q‖ ≤ 2) (m : dist z x < R/16) :
    R*dist (mulAt c z q) (mulAt c x q) ≤ 544*dist z x := by
  let f := (quad c)^[q]
  have A : AnalyticOnNhd ℂ f univ := iterate_entire c q
  have U (w : ℂ) (u : w ∈ ball x (R/16)) : ‖deriv f w‖ ≤ 32 := by
    have Y := mem_ball.mp u
    have W (t : ℂ) (e : t ∈ ball w (R/16)) : dist (f t) y < R :=
      (Rotor.range h l (by linarith only [Y,mem_ball.mp e,dist_triangle t w x])).1
    have M : MapsTo f (ball w (R/16)) (closedBall (f w) (2*R)) := by
      intro t e
      rw [mem_closedBall]
      linarith only [W t e,W w (mem_ball_self (by positivity)),dist_triangle (f t) y (f w),dist_comm (f w) y]
    have F := Complex.norm_deriv_le_div_of_mapsTo_ball
      (A.differentiableOn.mono (subset_univ _)) M (by positivity)
    exact F.trans (by field_simp;norm_num)
  have B (w) : deriv f w = mulAt c w q := (state c w q).2.deriv
  have V : MapsTo (deriv f) (ball x (R/16)) (closedBall (deriv f x) 34) := by
    intro w p
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    rw [B x]
    linarith only [U w p,l]
  have D := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (A.deriv.differentiableOn.mono (subset_univ _)) V (mem_ball.mpr m)
  rw [B,B] at D
  field_simp at D
  linarith only [D]

public theorem period (t : 1 ≤ T) (a : 0 < α) (o : α ≤ 1)
    (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c x y : ℂ} {k q : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → 0 < q → q ≤ k+1 →
      L^2 ≤ dist x c → dist x c ≤ T*L^2 →
      Backward.Inverse c y x q (α*L^2) → ‖mulAt c x q‖ ≤ 2 →
      dist x y ≤ η*L^2 →
      ∃ z : ℂ, (quad c)^[q] z = z ∧ dist z x < ε*L^2 ∧
        dist (mulAt c z q) (mulAt c x q) < ε ∧ 1 < ‖mulAt c z q‖ := by
  let δ := min (α/16) (α*ε/544)
  have d : 0 < δ := by unfold δ;positivity
  have l : δ ≤ α/16 := min_le_left _ _
  have w : δ ≤ α*ε/544 := min_le_right _ _
  obtain ⟨η,p,H⟩ := nearby t o d (by linarith only [l,d])
  refine ⟨η,p,?_⟩
  intro c x y k q L h s b j m v g u D
  obtain ⟨z,G,Y⟩ := H h s b j m v g u D
  have W := mem_ball.mp G
  have P := h.pos
  have U : dist z x < α*ε/544*L^2 :=
    W.trans_le (mul_le_mul_of_nonneg_right w (sq_nonneg _))
  refine ⟨z,Y,U.trans_le (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)),?_,all_repelling s b Y⟩
  · linarith only [mul_le_mul_of_nonneg_right o e.le,e]
  have X := slope (by positivity) g u (show dist z x < α*L^2/16 by
    linarith only [W,mul_le_mul_of_nonneg_right l (sq_nonneg L)])
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ α*L^2 by positivity)
  linarith only [U,X]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
