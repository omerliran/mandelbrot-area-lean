module

public import MandelbrotArea.RimReturnGapSignCoverage
public import MandelbrotArea.RamifiedRival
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
# Excluding a diagonal meeting on the marked inverse itself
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

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma Mark.opening (m : Mark c y k L A) (h : Guided c n k L η) (b : 1 ≤ A) :
    ∃ z, quad c z = y ∧ Slow c z (k+1) (4*A) (2*A) := by
  obtain ⟨z,rfl⟩ := Ramified.root c y
  have H : (quad c)^[k+1] z = 0 := by rw [iterate_succ_apply];exact m.root
  have t := one_pos.trans_le b
  have x := h.pos
  have p : dist (quad c z) c = ‖z‖^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have w : ‖z‖ ≤ A*L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← p,mul_pow]
    exact m.close.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ b (by decide : 2 ≠ 0)) (sq_nonneg _))
  refine ⟨z,rfl,h.slow t h.short w H ?_⟩
  have P := m.along 0 (Nat.zero_le _)
  rw [Nat.sub_zero,iterate_zero_apply,critical_eq,iterate_zero_apply,p] at P
  have Y := h.root_value (Nat.succ_pos _) h.short H
  rw [Gap.after]
  apply le_of_mul_le_mul_right _ (by linarith only [Y,x] : 0 < ‖z‖)
  linarith only [P,mul_le_mul_of_nonneg_left Y t.le]

public lemma Mark.limit (m : Mark c (Y c) k L A) (s : InfiniteReturns c)
    (g : Pull c R k Y) (p : a ∈ ball c R) (e : Y a = a)
    (J : quad c z = Y c) : reach c z (k+1) ≤ dist a c := by
  have H : (quad c)^[k+1] z = 0 := by rw [iterate_succ_apply,J];exact m.root
  by_contra! U
  obtain ⟨D,l,d⟩ := exists_between (lt_min (mem_ball.mp p) U)
  have x := dist_nonneg.trans_lt l
  obtain ⟨f,X,T⟩ := regular_of_lt s (Nat.succ_pos _) H (lt_min_iff.mp d).2
  have W : Route.Collision c z (k+1) D :=
    ⟨1,k,Y,a,by omega,by omega,Route.restrict g (ball_subset_ball (lt_min_iff.mp d).1.le),
      J.symm,mem_ball.mpr l,e⟩
  exact W.blocks x X T

public theorem diagonal (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ A) (p : 0 < δ) :
    ∀ᶠ k in atTop, ∀ {n : ℕ} {L R η : ℝ} {Y : ℂ → ℂ} {a : ℂ},
      Guided c n k L η → Mark c (Y c) k L A → clear c R k → Pull c R k Y →
      0 < R → (1+δ)*dist a c ≤ R → Y a ≠ a := by
  obtain ⟨W,t,G⟩ := local_score_bound (by linarith only [b] : 0 < 4*A)
    (by linarith only [b] : 1 ≤ 2*A) p
  have F : {H : ↑components | score c H ≤ W}.Finite :=
    Classical.byContradiction fun h ↦ f (infinite_scores t h)
  filter_upwards [(F.eventually_all (p:=fun H k ↦ period H < k)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))] with k V
  intro n L R η Y a h m v g q u e
  have D : dist a c < R := by
    by_contra! r
    linarith only [u,r,mul_pos p (q.trans_le r)]
  obtain ⟨z,J,S⟩ := m.opening h b
  obtain ⟨H,T⟩ := stops s (Nat.succ_pos _) S.1
  have B : dist c (central H).val ≤ dist a c := T.dist_eq.trans_le
    (m.limit s g (mem_ball.mpr D) e J)
  have L₀ := period_pos H
  have I : period H = k+1 := by
    have W := T.le
    by_contra l
    exact v _ (mem_ball.mpr (by rw [dist_comm];exact B.trans_lt D))
      _ (by omega : period H-1 < k) (central_hit H).hit
  apply (show ¬period H < k by omega)
  apply V H
  apply G s S T
  intro U y
  have l := period_pos U
  have w : period U < period H := by unfold Different at y;omega
  have x : R ≤ dist (central U).val c :=
    le_of_not_gt (fun d ↦ v _ (mem_ball.mpr d) _ (by omega : period U-1 < k) (central_hit U).hit)
  have E := dist_triangle (central U).val (central H).val c
  rw [dist_comm (central H).val] at E
  linarith only [E,x,B,u,mul_le_mul_of_nonneg_left B p.le]

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
