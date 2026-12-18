module

public import MandelbrotArea.SurgeryShellTrim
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
# Coverage and the obstruction after annular packing
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shell

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public lemma large (c : ℂ) (B : ℝ) (l : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ d, B < reduced c n C d := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_gt_atTop B),eventually_gt_atTop 0] with n y u d
  have j : (n:ℝ) ≤ ((n:ℝ)+1)^3*C :=
    (le_add_of_nonneg_right zero_le_one).trans ((le_self_pow₀ (by simp) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) l))
  have q := lt_of_lt_of_le y (Real.log_le_log (by positivity) j)
  have v : 0 ≤ ∑ G ∈ unseen c n d, times n G := Finset.sum_nonneg fun G _ ↦ times_nonneg _ _
  rw [reduced]
  linarith only [v,q]

public theorem coverage (s : c ∉ attracting) (l : 1 ≤ C) (b : 0 < B)
    (w : ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Cluster.Nearest c n H ∧
      reduced c n C (dist c (central H).val) ≤ B*(times n H)^2) :
    Ample c := by
  apply Prefix.coverage s l (show 0 < 16*B by positivity)
  refine (w.and_eventually (large c (B*(10^34)^2) l)).mono ?_
  rintro n ⟨⟨m,H,h,y⟩,v⟩
  have p := center_dist_pos s H
  have k : 10^34 ≤ times n H := by
    by_contra! j
    exact (v _).not_ge (y.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (times_nonneg n H) j.le 2) b.le))
  refine ⟨m,H,2*dist c (central H).val,2,h,k,by positivity,by norm_num,le_rfl,by linarith only,?_⟩
  linarith only [y,trim s l m h rfl]

public theorem obstruction (s : c ∉ attracting) (l : 1 ≤ C) (f : ¬Ample c) (b : 0 < B) :
    ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
      B*(times n H)^2 < reduced c n C (dist c (central H).val) := by
  by_contra! h
  exact f (coverage s l b h)

end Shell

end
end MandelbrotArea.Periods.Surgery
