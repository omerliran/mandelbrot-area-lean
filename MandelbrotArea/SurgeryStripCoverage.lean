module

public import MandelbrotArea.SurgeryStripCount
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
# Coverage using only centers in the chosen thin annulus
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


@[expose] public def cost (c : ℂ) (n : ℕ) (C R T : ℝ) :=
  10^27*T^2*(1+Real.log (((n:ℝ)+1)^3*C)+weight c n R)

public theorem estimate (s : c ∉ attracting) (b : 1 ≤ C) (m : Low c C n)
    (h : Cluster.Nearest c n H) (a : 1 ≤ T) (v : R ≤ 2*dist c (central H).val)
    (k : R ≤ T*(R-dist c (central H).val)) (p : 0 < R) :
    times n H * Real.log (dist c (central H).val * jac H) ≤ cost c n C R T := by
  have q := one_pos.trans_le a
  have g := (sub_pos.mp (pos_of_mul_pos_right (p.trans_le k) q.le)).le
  have u := local_data s h g
  have j : C ≤ ((n:ℝ)+1)^3*C := le_mul_of_one_le_left (zero_le_one.trans b)
    (one_le_pow₀ (by simp))
  exact (u.signed a b k h.1 m).trans (reduce a (Real.log_nonneg (b.trans j)) u.large
    (Real.log_le_log (one_pos.trans_le b) j) (mass_le s h p v) (row s g))

public theorem contact (s : c ∉ attracting) (b : 1 ≤ C) (m : Low c C n)
    (h : Cluster.Nearest c n H) (a : 1 ≤ T) (v : R ≤ 2*dist c (central H).val)
    (k : R ≤ T*(R-dist c (central H).val)) (p : 0 < R)
    (l : cost c n C R T ≤ times n H * (B+Real.log (times n H))) :
    dist c (central H).val * jac H ≤ Real.exp B * times n H := by
  have z := one_pos.trans_le (times_one h.1)
  rw [← Real.log_le_log_iff (mul_pos (center_dist_pos s H) (jac_pos H)) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' z.ne',Real.log_exp]
  exact le_of_mul_le_mul_left ((estimate s b m h a v k p).trans l) z

public theorem coverage (s : c ∉ attracting) (b : 1 ≤ C)
    (w : ∃ᶠ n in atTop, Low c C n ∧ ∃ (H : ↑components) (R T : ℝ), Cluster.Nearest c n H ∧
      1 ≤ T ∧ R ≤ 2*dist c (central H).val ∧ R ≤ T*(R-dist c (central H).val) ∧ 0 < R ∧
      cost c n C R T ≤ times n H * (B+Real.log (times n H))) : Ample c := by
  apply Parabola.coverage s (Real.exp_pos B)
  refine w.mono ?_
  rintro n ⟨m,H,R,T,h,a,v,k,p,l⟩
  exact ⟨H,h,contact s b m h a v k p l⟩

public theorem obstruction (s : c ∉ attracting) (b : 1 ≤ C) (f : ¬Ample c) (B : ℝ) :
    ∀ᶠ n in atTop, Low c C n → ∀ (H : ↑components) (R T : ℝ), Cluster.Nearest c n H →
      1 ≤ T → R ≤ 2*dist c (central H).val → R ≤ T*(R-dist c (central H).val) → 0 < R →
      times n H * (B+Real.log (times n H)) < cost c n C R T := by
  by_contra! w
  exact f (coverage s b w)

end Strip

end
end MandelbrotArea.Periods.Surgery
