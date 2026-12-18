module

public import MandelbrotArea.RimReturnGapSlideSlope
import Ray.Analytic.Log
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
# A landing at zero through a shifted disk with finite clearance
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

public lemma shift_width (s : NoShort c (k+1)) (p : 0 < L)
    (b : ‖w‖ ≤ L/4) (h : Expansion.Pullback c w k (L/2) g) :
    ‖deriv g 0‖ ≤ 4*(dist (g 0) c + 2*L^2) := by
  have m (z) (q : z ∈ disk) : (quad c)^[k+1] (g z) ∈ closedBall c (L^2) := by
    have t := dist_triangle ((quad c)^[k] (g z)) w 0
    rw [dist_zero_right,dist_zero_right] at t
    rw [mem_closedBall,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      linarith only [t,b,p,mem_ball.mp (coord_at h q).1]) _
  obtain ⟨u,Q,W⟩ := omitted s (sq_pos_of_pos p) m
  have H := (show Sheet g from ⟨h.ana,h.inj⟩).quarter Q
  linarith only [H,W,dist_triangle_right (g 0) u c]

public theorem shift (s : NoShort c (k+1)) (p : 0 < L)
    (u : ∀ i < k, L ≤ ‖critical i c‖) (e : (quad c)^[k] x = w)
    (b : ‖w‖ ≤ L/4) :
    ∃ z, (quad c)^[k] z = 0 ∧ dist z c ≤ 9*dist x c + 16*L^2 ∧
      ‖mulAt c z k‖ ≤ 16*‖mulAt c x k‖ ∧
      ∀ i < k, ‖(quad c)^[i] x‖ ≤ 9*‖(quad c)^[i] z‖ := by
  have A : 0 < L/2 := by positivity
  have T (i) (q : i < k) : L/2 ≤ dist (critical i c) w := by
    have H := dist_triangle (critical i c) w 0
    rw [dist_zero_right,dist_zero_right] at H
    linarith only [H,b,p,u i q]
  obtain ⟨g,h,r⟩ := land A e T
  obtain ⟨v,j,M,K⟩ := h.locate (v:=0) (by rw [dist_zero_left];linarith only [b])
  have B : ‖v‖ ≤ 1/2 := by
    have D := (coord_at h j).2
    rw [M,coord,zero_sub] at D
    rw [← D,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg A.le,div_le_iff₀ A]
    linarith only [b]
  rw [← r]
  refine ⟨g v,M,?_,K,?_⟩
  · have S := Univalent.growth h.ana h.inj (mem_ball_zero_iff.mp j)
    rw [← dist_eq_norm,le_div_iff₀ (sq_pos_of_pos
      (sub_pos.mpr (mem_ball_zero_iff.mp j)))] at S
    have Q : (1/2:ℝ)^2 ≤ (1-‖v‖)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [B]) _
    linarith only [S,mul_le_mul_of_nonneg_left Q (dist_nonneg (x:=g v) (y:=g 0)),
      shift_width s p b h,mul_le_mul_of_nonneg_left B (norm_nonneg (deriv g 0)),
      dist_triangle (g v) (g 0) c]
  intro i l
  have J : stretch ‖v‖ ≤ 9 :=
    (stretch_mono (norm_nonneg _) B (by norm_num)).trans_eq (by norm_num [stretch])
  exact (before h j l).trans (mul_le_mul_of_nonneg_right J (norm_nonneg _))

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
