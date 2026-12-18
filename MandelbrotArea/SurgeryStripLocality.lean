module

public import MandelbrotArea.SurgeryMarginFloor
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
# A parameter disk controlled only by its own centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Strip

open Visits
open scoped Classical
open Crowd Circuit
open Expansion

variable {H G : ↑components} {D d α β T u h₀ : ℝ}

public structure Local (c : ℂ) (n : ℕ) (R A : ℝ) : Prop where
  outside : c ∉ attracting
  pos : 0 < R
  large : 1 ≤ A
  bounded : ∀ G ∈ Circuit.near c n R, times n G ≤ A

public lemma Local.clear (u : Local c n R A) :
    ∃ j : ℕ, j ≤ n ∧ Schottky.clear c R j ∧ (n:ℝ) ≤ 2*A*((j:ℝ)+1) := by
  by_cases k : (Circuit.near c n R).Nonempty
  · obtain ⟨H,b,h⟩ := (Circuit.near c n R).exists_min_image period k
    have t := (Circuit.mem_near.mp b).1
    have p := period_pos H
    refine ⟨period H-1,by omega,?_,?_⟩
    · intro w e i v m
      obtain ⟨G,rfl,f⟩ := LocalSize.hit m
      have l := Nat.le_of_dvd (Nat.succ_pos _) f
      have q := h G (Circuit.mem_near.mpr ⟨by omega,(dist_comm _ _).le.trans (mem_ball.mp e).le⟩)
      omega
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel p]
    linarith only [Approach.period_lower t,mul_le_mul_of_nonneg_right (u.bounded _ b)
      (Nat.cast_nonneg (α:=ℝ) (period H))]
  refine ⟨n,le_rfl,?_,?_⟩
  · intro w e i v m
    obtain ⟨G,rfl,f⟩ := LocalSize.hit m
    have l := Nat.le_of_dvd (Nat.succ_pos _) f
    exact k ⟨G,Circuit.mem_near.mpr ⟨by omega,(dist_comm _ _).le.trans (mem_ball.mp e).le⟩⟩
  linarith only [u.large,mul_le_mul_of_nonneg_right u.large (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

public lemma low_mark (s : c ∉ attracting) (a : 1 ≤ L)
    (h : R < dist c (central G).val)
    (v : R ≤ L*(R-dist c (Dirichlet.g G z))) :
    1 ≤ 16*L*‖z‖ := by
  have b := one_pos.trans_le a
  rcases le_total ‖z‖ (1/2) with t|t
  · have j := disk_increment s G t
    have w : dist c (central G).val ≤ L*(dist c (central G).val-dist c (Dirichlet.g G z)) := by
      linarith only [v,le_mul_of_one_le_left (sub_nonneg.mpr h.le) a]
    apply le_of_mul_le_mul_right _ (center_dist_pos s G)
    linarith only [w,mul_le_mul_of_nonneg_left j b.le,mul_le_mul_of_nonneg_left
      (dist_triangle c (Dirichlet.g G z) (central G).val) b.le]
  linarith only [a,mul_le_mul_of_nonneg_left t b.le]

end Strip

end
end MandelbrotArea.Periods.Surgery
