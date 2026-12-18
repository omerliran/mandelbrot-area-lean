module

public import MandelbrotArea.SurgeryApproachProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Physical shrinking of all bounded local profiles and escape from old components
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Approach

open Visits
open scoped ComplexConjugate Classical
variable {H G : ↑components} {d K η α ρ : ℝ}

open Crowd

public theorem shrink (s : c ∉ attracting) (a : 1 ≤ C) (u : 1 ≤ A) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Profile c C A n H → radius c C n H < ε := by
  by_contra! f
  obtain ⟨_,F,_,_⟩ := f.exists
  have w (m : ℕ) : ∃ G : ↑components,
      dist c (central G).val ≤ (1/2:ℝ)^m * dist c (central F).val := by
    induction m with
    | zero => exact ⟨F,by simp⟩
    | succ m ih =>
      obtain ⟨G,k⟩ := ih
      obtain ⟨n,⟨V,h,_⟩,r⟩ := (f.and_eventually (exclude s a u G)).exists
      have q := r V h
      rw [radius] at q
      refine ⟨V,?_⟩
      rw [pow_succ]
      linarith only [k,q,center_dist_pos s V,
        mul_le_mul_of_nonneg_right (width_four C n V) (center_dist_pos s V).le]
  obtain ⟨m,t⟩ := exists_pow_lt_of_lt_one (div_pos e (center_dist_pos s F))
    (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨G,k⟩ := w m
  obtain ⟨_,⟨V,h,b⟩,r⟩ := (f.and_eventually (exclude s a u G)).exists
  linarith only [k,r V h,b,e,(lt_div_iff₀ (center_dist_pos s F)).mp t]

public theorem no_fixed (u : InfiniteReturns c) (a : 1 ≤ C) (v : 1 ≤ A) (G : ↑components) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Profile c C A n H →
      ¬ Passage c n (dist c (central H).val) (Crowd.width C n H) (A*times n H) G := by
  obtain ⟨ε,p,h⟩ := separation u G
  filter_upwards [shrink u.exceptional_mem.2 a v p] with n y H k t
  exact (y H k).not_ge (t.separation h)

end Approach

end
end MandelbrotArea.Periods.Surgery
