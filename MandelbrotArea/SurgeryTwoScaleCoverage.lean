module

public import MandelbrotArea.SurgeryTwoScaleAbsorb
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
# The nearest annulus count criterion at arbitrary period cutoffs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TwoScale

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public lemma late (c : ℂ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ R, B < burden c n 1 R := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_gt_atTop B),eventually_gt_atTop 0] with n y u R
  have j : (n:ℝ) ≤ ((n:ℝ)+1)^3 :=
    (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by simp) (by norm_num))
  have q := lt_of_lt_of_le y (Real.log_le_log (by positivity) j)
  have v : 0 ≤ Strip.weight c n R := Finset.sum_nonneg fun G _ ↦ times_nonneg _ _
  rw [burden,mul_one]
  linarith only [v,q]

public theorem coverage (s : c ∉ attracting) (b : 1 ≤ B)
    (w : ∃ᶠ n in atTop, ∃ (H : ↑components) (R T : ℝ), Cluster.Nearest c n H ∧
      0 < R ∧ 1 ≤ T ∧ R ≤ 2*dist c (central H).val ∧
      R ≤ T*(R-dist c (central H).val) ∧ T^3*burden c n 1 R ≤ B*(times n H)^2) :
    Ample c := by
  have p := one_pos.trans_le b
  have v := Real.log_pos (show 1 < 4*10^62*B by linarith only [b])
  apply Parabola.coverage s (show 0 < 2*10^42*B*Real.log (4*10^62*B) by positivity)
  refine (w.and_eventually (late c (B*(10^34)^2))).mono ?_
  rintro n ⟨⟨H,R,T,h,r,a,g,y,u⟩,l⟩
  have k : 10^34 ≤ times n H := by
    by_contra! j
    have q := le_mul_of_one_le_left (zero_le_one.trans (Shell.burden_one c n R le_rfl))
      (one_le_pow₀ a (n:=3))
    exact (l R).not_ge ((q.trans u).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (times_nonneg n H) j.le 2) p.le))
  have t : Path c n H R T := ⟨s,h,k,r,a,g,y⟩
  exact ⟨H,h,t.estimate p u⟩

public theorem obstruction (s : c ∉ attracting) (b : 1 ≤ B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ (H : ↑components) (R T : ℝ), Cluster.Nearest c n H →
      0 < R → 1 ≤ T → R ≤ 2*dist c (central H).val →
      R ≤ T*(R-dist c (central H).val) → B*(times n H)^2 < T^3*burden c n 1 R := by
  by_contra! h
  exact f (coverage s b h)

end TwoScale

end
end MandelbrotArea.Periods.Surgery
