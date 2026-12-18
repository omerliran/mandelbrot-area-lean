module

public import MandelbrotArea.SurgeryAccessDisk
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
# A necessary zero-free disk phenomenon under failure of coverage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

/-- A single univalent disk based at c in the complete tail region. -/
@[expose] public def diskAt (f : ℂ → ℂ) (c : ℂ) (n : ℕ) (B : ℝ) : Prop :=
  AnalyticOnNhd ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = c ∧
  MapsTo f (ball 0 1) (tailRegion n B)

public theorem region_coverage (u : c ∉ attracting) (b : 1 ≤ B) (l : s < 1)
    (q : ∃ᶠ n in atTop, ∃ f, diskAt f c n B ∧ ∃ w, ‖w‖ < s ∧ dyn (f w) n = 0) :
    Ample c := by
  by_cases d : 0 < s
  · have t : s < (1+s)/2 := by linarith
    have e : s/((1+s)/2) < 1 := (div_lt_one (d.trans t)).mpr t
    apply access_coverage u b e
    refine q.mono ?_
    rintro n ⟨_,⟨a,i,y,k⟩,_,r,h⟩
    exact access_disk b t (by linarith) a i y k r h
  obtain ⟨_,_,_,w,e,_⟩ := q.exists
  exact (d ((norm_nonneg w).trans_lt e)).elim

public theorem no_contacts (u : c ∉ attracting) (h : ¬Ample c) (b : 1 ≤ B) (l : s < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f, diskAt f c n B → ∀ w, ‖w‖ < s → dyn (f w) n ≠ 0 := by
  by_contra! q
  exact h (region_coverage u b l q)

public lemma prefix_nonzero (v : dyn x n ≠ 0) (t : j ≤ n) : dyn x j ≠ 0 :=
  fun e ↦ v (by rw [tail_eq t,e,zero_mul])

public lemma orbit_nonzero (v : dyn x n ≠ 0) (t : j < n) : critical j x ≠ 0 :=
  fun e ↦ prefix_nonzero v t (by rw [dyn_succ,e,mul_zero,zero_mul])

public lemma suffix_nonzero (v : dyn x n ≠ 0) (t : j ≤ n) : tail n j x ≠ 0 :=
  fun e ↦ v (by rw [tail_eq t,e,mul_zero])

public theorem zero_free (u : c ∉ attracting) (h : ¬Ample c) (b : 1 ≤ B) (l : s < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f, diskAt f c n B → ∀ w, ‖w‖ < s →
      (∀ i ≤ n, dyn (f w) i ≠ 0 ∧ tail n i (f w) ≠ 0) ∧
      ∀ i < n, critical i (f w) ≠ 0 := by
  filter_upwards [no_contacts u h b l] with n m f a w r
  have d := m f a w r
  exact ⟨fun _ v ↦ ⟨prefix_nonzero d v,suffix_nonzero d v⟩,fun _ v ↦ orbit_nonzero d v⟩

end
end MandelbrotArea.Periods.Surgery
