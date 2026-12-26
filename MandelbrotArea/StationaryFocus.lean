module

public import MandelbrotArea.StationaryUniform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Coordinates based at a closest mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
/-- A singular marked configuration with a second mark closest to the
mark of smallest radius. The distance to it sets the complex scale. -/
public structure Focus extends Sample where
  j : ℕ
  hj : j < p
  apart : point c z h ≠ point c z j
  upper : dist (point c z h) (point c z j) ≤ 16 * r h
  nearest : ∀ k < p, point c z k ≠ point c z h →
    dist (point c z h) (point c z j) ≤ dist (point c z h) (point c z k)

namespace Focus

public abbrev ℓ (S : Focus) := S.X S.j - S.X S.h
public abbrev Ψ (S : Focus) (x : ℂ) := S.X S.h + S.ℓ*x
public abbrev back (S : Focus) (y : ℂ) := (y - S.X S.h) / S.ℓ
public abbrev Y (S : Focus) (k : ℕ) := (quad S.c)^[k] ∘ S.Ψ
public abbrev G (S : Focus) (k : ℕ) := S.back ∘ S.Y k
public abbrev d (S : Focus) (k : ℕ) := mulAt S.c (S.X S.h) k
public abbrev B (S : Focus) (k : ℕ) := S.back (S.X k)
public abbrev D (S : Focus) (k : ℕ) := S.ℓ * S.d k
public abbrev W (S : Focus) (k : ℕ) (x : ℂ) := (S.G k x - S.G k 0) / S.d k
public abbrev Hret (S : Focus) := S.G S.p
public abbrev Z (S : Focus) := S.B '' Iio S.p

variable (S : Focus)

public lemma scale_ne : S.ℓ ≠ 0 := sub_ne_zero.mpr S.apart.symm

public lemma scale_dist : ‖S.ℓ‖ = dist (S.X S.h) (S.X S.j) :=
  (dist_eq_norm _ _).symm.trans (dist_comm _ _)

public lemma scale_upper : ‖S.ℓ‖ ≤ 16 * S.r S.h := S.scale_dist.trans_le S.upper

public lemma scale_lower : S.r S.h ≤ ‖S.ℓ‖ := by
  rw [S.scale_dist]
  exact (S.fr _ S.hh).2.1 _ S.hj (fun t ↦ S.apart (congrArg S.X t))

@[simp] public lemma psi_back (x : ℂ) : S.Ψ (S.back x) = x := by
  unfold Ψ back
  rw [mul_div_cancel₀ _ S.scale_ne,add_sub_cancel]

@[simp] public lemma back_psi (x : ℂ) : S.back (S.Ψ x) = x := by
  unfold Ψ back
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ S.scale_ne]

@[simp] public lemma psi_zero : S.Ψ 0 = S.X S.h := by simp [Ψ]
@[simp] public lemma psi_one : S.Ψ 1 = S.X S.j := by simp [Ψ,ℓ]

public lemma back_dist (x y : ℂ) : dist (S.back x) (S.back y) = dist x y / ‖S.ℓ‖ := by
  rw [dist_eq_norm,back,back,← sub_div,sub_sub_sub_cancel_right,norm_div,dist_eq_norm]

public lemma psi_dist (x y : ℂ) : dist (S.Ψ x) (S.Ψ y) = ‖S.ℓ‖ * dist x y := by
  rw [dist_eq_norm,Ψ,Ψ,add_sub_add_left_eq_sub,← mul_sub,norm_mul,dist_eq_norm]

public lemma separated {i j : ℕ} (hi : i < S.p) (hj : j < S.p) (ne : i ≠ j) :
    1/16 ≤ dist (S.B i) (S.B j) := by
  have h := (S.small i hi).trans ((S.fr i hi).2.1 j hj ne)
  rw [B,B,S.back_dist,le_div_iff₀ (norm_pos_iff.mpr S.scale_ne)]
  linarith only [h,S.scale_upper]

@[simp] public lemma B_zero : S.B S.h = 0 := by simp [B,back]
@[simp] public lemma B_one : S.B S.j = 1 := by
  rw [B,← S.psi_one,S.back_psi]

public lemma unit {x : ℂ} (m : x ∈ S.Z) (ne : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨k,hk,rfl⟩ := m
  have n : S.X k ≠ S.X S.h := fun t ↦ ne ((congrArg S.back t).trans S.B_zero)
  rw [← dist_zero_left,← S.B_zero,B,B,S.back_dist,le_div_iff₀
    (norm_pos_iff.mpr S.scale_ne),one_mul,S.scale_dist]
  exact S.nearest k hk n

public lemma d_lower {k : ℕ} (hk : k ≤ S.p) : 1 ≤ ‖S.d k‖ := by
  have h := ratios S.e S.pos S.lo.le S.s S.fr S.hh (show k ≤ 2*S.p by omega)
  exact (le_of_mul_le_mul_right ((one_mul _).trans_le
    ((S.small _ (Nat.mod_lt (S.h+k) S.pos)).trans h.1)) (S.rp S.hh))

public lemma d_ne {k : ℕ} (hk : k ≤ S.p) : S.d k ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (S.d_lower hk))

@[simp] public lemma d_last : S.d S.p = S.μ := turn S.e S.pos S.h

end Focus

end
end MandelbrotArea.Periods.Stationary
