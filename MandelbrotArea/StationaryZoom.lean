module

public import MandelbrotArea.StationaryFocus
public import MandelbrotArea.StationaryNearest
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Forward iterates in nearest-neighbor coordinates

Conjugating every iterate by the same affine chart preserves composition
and cancels the two derivative scale factors. Univalence of the return
on a physical disk then gives univalence of every prefix on a common disk.
-/

open Set Function Metric

namespace MandelbrotArea.Periods.Stationary.Focus
noncomputable section

variable (S : Focus)

public lemma Y_hasDerivAt (k : ℕ) (x : ℂ) :
    HasDerivAt (S.Y k) (mulAt S.c (S.Ψ x) k * S.ℓ) x := by
  have h : HasDerivAt S.Ψ S.ℓ x := by
    have d := ((hasDerivAt_id' x).const_mul S.ℓ).const_add (S.X S.h)
    rw [mul_one] at d
    exact d
  exact (state S.c (S.Ψ x) k).2.comp x h

public lemma G_hasDerivAt (k : ℕ) (x : ℂ) :
    HasDerivAt (S.G k) (mulAt S.c (S.Ψ x) k) x := by
  have d := ((S.Y_hasDerivAt k x).sub_const (S.X S.h)).div_const S.ℓ
  rw [mul_div_cancel_right₀ _ S.scale_ne] at d
  exact d

public lemma Y_entire (k : ℕ) : Differentiable ℂ (S.Y k) :=
  fun x ↦ (S.Y_hasDerivAt k x).differentiableAt

public lemma G_entire (k : ℕ) : Differentiable ℂ (S.G k) :=
  fun x ↦ (S.G_hasDerivAt k x).differentiableAt

public lemma G_deriv (k : ℕ) : deriv (S.G k) 0 = S.d k := by
  rw [(S.G_hasDerivAt k 0).deriv,S.psi_zero]

public lemma G_zero (k : ℕ) : S.G k 0 = S.B ((S.h+k)%S.p) := by
  rw [G,Y,comp_apply,comp_apply,S.psi_zero,S.rotate S.hh k]

public lemma G_last : S.Hret 0 = 0 := by
  rw [Hret,S.G_zero,Nat.add_mod_right,Nat.mod_eq_of_lt S.hh,S.B_zero]

public lemma G_mul (k l : ℕ) : S.G (k+l) = S.G k ∘ S.G l := by
  funext x
  simp only [G,Y,comp_apply,S.psi_back,iterate_add_apply]

/-- The factor sixteen accounts for the upper bound on the size of
the nearest-neighbor scale relative to the smallest frame radius. -/
public theorem G_inj {R : ℝ} (rp : 0 < R)
    (u : InjOn S.F (ball (S.X S.h) (16*R*S.r S.h))) {k : ℕ} (hk : k ≤ S.p) :
    InjOn (S.G k) (ball 0 R) := by
  have maps : MapsTo S.Ψ (ball 0 R) (ball (S.X S.h) (16*R*S.r S.h)) := by
    intro x hx
    rw [mem_ball,← S.psi_zero,S.psi_dist]
    apply (mul_lt_mul_of_pos_left (mem_ball.mp hx) (norm_pos_iff.mpr S.scale_ne)).trans_le
    exact (mul_le_mul_of_nonneg_right S.scale_upper rp.le).trans_eq (by ring)
  have l : LeftInverse S.back S.Ψ := S.back_psi
  have r : LeftInverse S.Ψ S.back := S.psi_back
  exact r.injective.injOn.comp ((S.inj_prefix u hk).comp l.injective.injOn maps) (mapsTo_univ _ _)

end
end MandelbrotArea.Periods.Stationary.Focus
