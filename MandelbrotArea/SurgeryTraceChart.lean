module

public import MandelbrotArea.SurgeryWidth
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
# Affine charts from one controlled terminal contact
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


public lemma cost (u : c ∉ attracting) (l : 0 < L) (b : 1 ≤ B) (v : 0 < n)
    (h : period V ∣ n)
    (d : ∀ z ∈ ball (central V).val (dist c (central V).val/L), ‖dyn z n‖ ≤ B) :
    dist c (central V).val * jac V ≤ 2*B*L := by
  have p := Nat.le_of_dvd v h
  have k := div_pos (Visits.center_dist_pos u V) l
  rw [← div_le_iff₀ l,← div_mul_eq_mul_div]
  apply Tower.price_disk p k (zero_le_one.trans b)
  intro z e
  rw [Nat.mod_eq_zero_of_dvd h,tail_zero]
  exact (d z e).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ b
      (show 1 ≤ n/period V from Nat.div_pos p (period_pos V)))

public theorem Trace.chart (h : Trace c q S m E) (a : Perturb.Fixed c q U S η)
    (u : c ∉ attracting) (l : 0 < L) (b : 1 ≤ B) (p : 1 < q) (v : 0 < m)
    (t : x ∈ E) (y : x ∈ ball c η) (e : point x 0 (m*q) = 0)
    (d : ∀ z ∈ ball x (dist c x/L), ‖dyn z (m*q)‖ ≤ B) :
    (∃ D, closure U ⊆ D ∧ Level x q S D) ∧
    ∃ V : ↑components, (central V).val = x ∧ q ∣ period V ∧ period V ∣ m*q ∧
      dist c (central V).val * jac V ≤ 2*B*L ∧
      Distortion.Chart c V (1/(4*(2*B*L))) (16*π) := by
  obtain ⟨j,V,rfl,g,k⟩ := h.contact a p t y v le_rfl e
  have r := cost u l b (Nat.mul_pos v (by omega : 0 < q)) k d
  exact ⟨j,V,rfl,g,k,r,chart_at_center u (by positivity) r⟩

public lemma late (h : ¬Ample c) (p : 0 < A) :
    ∀ᶠ q in atTop, ∀ V : ↑components, q ∣ period V →
      A < dist c (central V).val * jac V := by
  have t : Set.Finite {V : ↑components | score c V ≤ A^2} :=
    Classical.byContradiction fun s ↦ h (Visits.infinite_scores (sq_pos_of_pos p) s)
  filter_upwards [(t.eventually_all (p:=fun V q ↦ period V < q)).mpr
    (fun V _ ↦ eventually_gt_atTop (period V))] with q j V k
  by_contra! d
  exact (j V (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) d 2)).not_ge
    (Nat.le_of_dvd (period_pos V) k)

end Terminal

end
end MandelbrotArea.Periods.Surgery
