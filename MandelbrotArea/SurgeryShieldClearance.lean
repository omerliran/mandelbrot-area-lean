module

public import MandelbrotArea.SurgeryShieldStable
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Finite precritical depth controls all subsequent depths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public lemma regular (v : ∀ j < m, (quad c)^[j] x ≠ 0) : mulAt c x m ≠ 0 := by
  induction m with
  | zero => exact one_ne_zero
  | succ m ih =>
    rw [mulAt_step]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (v _ (Nat.lt_succ_self _)))
      (ih (fun _ l ↦ v _ (Nat.lt_succ_of_lt l)))

public lemma nearest (c p : ℂ) (m : ℕ) :
    ∃ y, ∃ i ≤ m, (quad c)^[i] y = 0 ∧ dist y p ≤ ‖p‖ ∧
      ∀ z, ∀ j ≤ m, (quad c)^[j] z = 0 → dist y p ≤ dist z p := by
  have d := Punctures.zeros_finite c m
  have h : 0 ∈ d.toFinset := d.mem_toFinset.mpr ⟨0,Nat.zero_le m,rfl⟩
  obtain ⟨y,a,v⟩ := d.toFinset.exists_min_image (fun y ↦ dist y p) ⟨0,h⟩
  obtain ⟨i,k,t⟩ := d.mem_toFinset.mp a
  exact ⟨y,i,k,t,by simpa using v 0 h,fun z j u l ↦
    v _ (d.mem_toFinset.mpr ⟨j,u,l⟩)⟩

public theorem clearance (d : Capture.Large c p n g U) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (a : 8 ≤ k*(1-‖mulAt c p (n+1)‖)) :
    ∃ y, ∃ i ≤ (n+1)+(n+1)*k, (quad c)^[i] y = 0 ∧ dist y p ≤ ‖p‖ ∧
      ∀ z, ∀ j, (quad c)^[j] z = 0 →
        dist y p ≤ loss (factor (1-‖mulAt c p (n+1)‖))*dist z p := by
  let B := factor (1-‖mulAt c p (n+1)‖)
  let m := (n+1)*k
  obtain ⟨y,i,l,o,j,t⟩ := nearest c p ((n+1)+m)
  have b : 1 ≤ B := factor_large (sub_pos.mpr d.phase.multiplier_lt)
    (sub_le_self _ (norm_nonneg _))
  have r : 0 < dist y p := by linarith only [avoidance d h o,d.pos]
  obtain ⟨w,v,s,q⟩ := companion d.phase (by linarith only [h])
  have e (z) (e₀ : z ∈ ball p (dist y p)) (u) (L : u ≤ (n+1)+m) :
      (quad c)^[u] z ≠ 0 := fun f ↦ (mem_ball.mp e₀).not_ge (t z u L f)
  have P (z) (e₀ : z ∈ ball p (dist y p)) : deriv ((quad c)^[m]) z ≠ 0 := by
    rw [(state _ _ _).2.deriv]
    exact regular (fun j hj ↦ e z e₀ j (by omega))
  have w₀ (z) (e₀ : z ∈ ball p (dist y p)) : (quad c)^[m] z ≠ w := by
    intro I
    apply e z e₀ ((n+1)+m) le_rfl
    rw [iterate_add_apply,I,v]
  have I := stable (f:=(quad c)^[m]) (fun z _ ↦ iterate_entire _ _ z (mem_univ _)) r
    (fun z l ↦ e _ l m (by omega)) w₀ (fixed d.phase k) b s q (puncture d h o) P
    (by rw [(state _ _ _).2.deriv]
        change ‖mulAt c p ((n+1)*k)‖ ≤ 1/32
        rw [Capture.weight d.phase,norm_pow]
        exact Depth.power (norm_nonneg _) a)
  have K : 0 < k := by
    by_contra! u
    rw [Nat.eq_zero_of_le_zero u,Nat.cast_zero,zero_mul] at a
    norm_num at a
  have M : 0 < m := Nat.mul_pos (Nat.succ_pos _) K
  refine ⟨y,i,l,o,j,fun z u L ↦ ?_⟩
  by_contra! V
  apply all_depths M I (fun z l ↦ P z (ball_subset_ball
    (div_le_self r.le (loss_large b)) l)) _ u L
  exact mem_ball.mpr ((lt_div_iff₀' (one_pos.trans_le (loss_large b))).mpr V)

end Shield

end
end MandelbrotArea.Periods.Surgery
