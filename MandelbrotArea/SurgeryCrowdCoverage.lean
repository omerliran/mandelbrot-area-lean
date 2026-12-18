module

public import MandelbrotArea.SurgeryCrowdWindow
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
# Unconditional concentration of distinct centers if coverage fails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Crowd

open Visits Cluster Circuit
open scoped Classical
variable {H G : ↑components} {I J : Finset (↑components)} {d t₀ : ℝ}

public lemma near_card (s : c ∉ attracting) (m : ℕ) (H : ↑components) :
    ∀ᶠ n in atTop, m < (near c n (dist c (central H).val)).card := by
  induction m generalizing H with
  | zero =>
    filter_upwards [eventually_ge_atTop (period H)] with n h
    exact Finset.card_pos.mpr ⟨H,mem_near.mpr ⟨h,le_rfl⟩⟩
  | succ m ih =>
    obtain ⟨G,d⟩ := closer s H
    filter_upwards [ih G,eventually_ge_atTop (period H)] with n k h
    let I := near c n (dist c (central G).val)
    have y : H ∉ I := fun t ↦ d.not_ge (mem_near.mp t).2
    have w : insert H I ⊆ near c n (dist c (central H).val) := by
      intro V v
      rcases Finset.mem_insert.mp v with rfl|z
      · exact mem_near.mpr ⟨h,le_rfl⟩
      obtain ⟨p,a⟩ := mem_near.mp z
      exact mem_near.mpr ⟨p,a.trans d.le⟩
    have b := Finset.card_le_card w
    rw [Finset.card_insert_of_notMem y] at b
    exact (Nat.succ_lt_succ k).trans_le b

public lemma no_fixed (s : c ∉ attracting) (C : ℝ) (m : ℕ) (H : ↑components) :
    ∀ᶠ n in atTop, m < (window c C n H).card := by
  filter_upwards [near_card s m H] with n h
  apply h.trans_le (Finset.card_le_card ?_)
  intro G w
  obtain ⟨t,d⟩ := mem_near.mp w
  exact mem_near.mpr ⟨t,by linarith only [d,center_dist_pos s H,
    mul_le_mul_of_nonneg_right (width_four C n H) (center_dist_pos s H).le]⟩

public theorem coverage (s : c ∉ attracting) (a : 1 ≤ C)
    (v : ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components,
      Selected c n H ∧ (window c C n H).card ≤ m) : Ample c := by
  have p := one_pos.trans_le a
  apply infinite_scores (c:=c) (sq_pos_of_pos
    (show 0 < C * Real.exp (529*(2*(m:ℝ)+1)) by positivity))
  intro t
  have w := (t.eventually_all (p:=fun H n ↦ m < (window c C n H).card)).mpr
    (fun H _ ↦ no_fixed s C m H)
  obtain ⟨_,⟨l,H,h,q⟩,e⟩ := (v.and_eventually w).exists
  exact q.not_gt (e H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
    (h.contact s a l q) 2))

public theorem obstruction (s : c ∉ attracting) (a : 1 ≤ C) (u : ¬Ample c) (m : ℕ) :
    ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Selected c n H →
      m < (window c C n H).card := by
  by_contra! y
  exact u (coverage s a y)

public theorem alternative :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Selected c n H) ∧
      (Ample c ∨ ∀ m : ℕ, ∀ᶠ n in atTop, Low c C n →
        ∀ H : ↑components, Selected c n H → m < (window c C n H).card) := by
  obtain ⟨C,a,p⟩ := frequent_low
  exact ⟨C,a,fun c u ↦ ⟨(p c u).and_eventually (selected_eventually c),
    or_iff_not_imp_left.mpr (obstruction u.exceptional_mem.2 a)⟩⟩

end Crowd

end
end MandelbrotArea.Periods.Surgery
