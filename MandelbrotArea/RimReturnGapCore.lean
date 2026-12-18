module

public import MandelbrotArea.RimReturnGapSlide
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
# A central disk free of all critical values of the complementary duration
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

public lemma crossing_scale (h : Expansion.Pullback c (critical m c) m B G)
    (a : G 0 = c) :
    ∃ L : ℝ, 0 < L ∧ ‖deriv G 0‖ = 64*L^2 ∧ ‖dyn c m‖*(64*L^2) = B := by
  have j := h.slope origin
  rw [a] at j
  have p := pos_of_mul_pos_right (h.pos.trans_eq j.symm) (norm_nonneg _)
  have E : ‖deriv G 0‖ = 64 * Real.sqrt (‖deriv G 0‖/64)^2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  exact ⟨Real.sqrt (‖deriv G 0‖/64),by positivity,E,by rw [← E];exact j⟩

public lemma central_clear (h : Expansion.Pullback c (critical m c) m B G)
    (a : G 0 = c) (p : 0 < L) (u : ‖deriv G 0‖ = 64*L^2)
    (t : ∀ i < n, i ≠ m → B ≤ dist (critical i c) (critical m c)) :
    ∀ k < n-m-1, L ≤ ‖critical k c‖ := by
  intro k l
  by_contra! b
  have j : quad c (critical k c) ∈ ball (G 0) (‖deriv G 0‖/4) := by
    rw [a,mem_ball,quad,dist_eq_norm,add_sub_cancel_right,norm_pow,u]
    linarith only [pow_lt_pow_left₀ b (norm_nonneg _) (by decide : (2:ℕ) ≠ 0),
      sq_pos_of_pos p]
  obtain ⟨v,w,e⟩ := koebe_quarter h.ana h.inj j
  have q := mem_ball.mp (coord_at h w).1
  rw [e,critical_eq,← iterate_succ_apply' (quad c) k,← iterate_add_apply,← critical_eq] at q
  exact q.not_ge (t _ (by omega) (by omega))

public lemma crossing_size (h : Expansion.Pullback c (critical m c) m B G)
    (a : G 0 = c) (p : 0 < L) (u : ‖deriv G 0‖ = 64*L^2)
    (e : ‖x‖ = 1/4096) (k : G x = quad c w) :
    L ≤ 16*‖w‖ ∧ ‖w‖ ≤ L/4 := by
  have q : ‖x‖ < 1 := by rw [e];norm_num
  have U := Univalent.growth h.ana h.inj q
  have T := Univalent.lower_growth h.ana h.inj q
  rw [k,a,quad,add_sub_cancel_right,norm_pow,e,u] at U T
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [T,sq_pos_of_pos p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [le_div_iff₀ (by norm_num)] at U
  linarith only [U,sq_pos_of_pos p]

public lemma pull_carry (P : Expansion.Pullback c y n R g) (v₀ : v ∈ disk) :
    (1-‖v‖)*‖mulAt c (g v) n‖ ≤ 8*‖mulAt c (g 0) n‖ ∧
      (1-‖v‖)^3 * ‖mulAt c (g 0) n‖ ≤ 2*‖mulAt c (g v) n‖ := by
  obtain ⟨M,K⟩ := Overlap.compact (show Sheet g from ⟨P.ana,P.inj⟩)
    (mem_ball_zero_iff.mp v₀) le_rfl
  have Q := P.slope origin
  have T := P.slope v₀
  have D := mul_pos (show 0 < ‖deriv g 0‖ from
    pos_of_mul_pos_right (P.pos.trans_eq Q.symm) (norm_nonneg _))
    (show 0 < ‖deriv g v‖ from pos_of_mul_pos_right (P.pos.trans_eq T.symm) (norm_nonneg _))
  constructor
  · apply le_of_mul_le_mul_right _ (pos_of_mul_pos_left D (norm_nonneg _))
    linarith only [Q,T,mul_le_mul_of_nonneg_right M (norm_nonneg (mulAt c (g v) n))]
  apply le_of_mul_le_mul_right _ (pos_of_mul_pos_right D (norm_nonneg _))
  linarith only [Q,T,mul_le_mul_of_nonneg_right K (norm_nonneg (mulAt c (g 0) n))]

public lemma before (P : Expansion.Pullback c y n R g)
    (v₀ : v ∈ disk) (t : k < n) :
    ‖(quad c)^[k] (g 0)‖ ≤ stretch ‖v‖ * ‖(quad c)^[k] (g v)‖ := by
  have h := Backward.through P (Nat.sub_le n k)
  rw [show n-(n-k)=k by omega] at h
  have e := (show Sheet _ from ⟨h.ana,h.inj⟩).opposite
    (Backward.omit_origin h (Nat.sub_pos_of_lt t)) (mem_ball_zero_iff.mp v₀)
  rwa [comp_apply,comp_apply,dist_zero_right,dist_zero_right] at e

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
