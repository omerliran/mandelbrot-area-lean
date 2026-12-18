module

public import MandelbrotArea.AttractingOrbit
public import MandelbrotArea.DiskPropagation
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exponential bookkeeping for the removed factors
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

variable {s : Finset ℂ}

public theorem root_type (l : k ≤ n) (h : z ∈ params n k) :
    z ∈ centers ∨ (ReturnJet.finiteCritical z ∧ z ∈ exceptional) := by
  have g := eq_neg_of_add_eq_zero_left ((mem l).mp h)
  by_cases v : point z 0 k = 0
  · rw [v,neg_zero] at g
    exact Or.inl ⟨n,g⟩
  right
  exact ReturnJet.opposite (j:=n+1-k) (by
    rw [Nat.sub_add_cancel (by omega),point,zero_start]
    exact g) (by omega) v

public lemma root_mem (l : k ≤ n) (h : z ∈ params n k) : z ∈ M :=
  (root_type l h).elim (fun u ↦ all_subset (centers_subset u)) (fun u ↦ u.2.1)

public lemma in_center (h : z ∈ attracting) (l : k ≤ n) (v : z ∈ params n k) :
    z ∈ centers := (root_type l v).resolve_right (fun u ↦ u.2.2 h)

public lemma small_value (h : z ∈ M) (n k : ℕ) : ‖equation n k z‖ ≤ 4 := by
  have u : ‖point z 0 k‖ ≤ 2 := by
    cases k with
    | zero => simp [point]
    | succ k => rw [point,zero_start]; exact critical_bound h _
  exact (norm_add_le _ _).trans (by linarith [critical_bound h n])

public lemma factors_analytic (s : Finset ℂ) (x : ℂ) : AnalyticAt ℂ (factors s) x := by
  induction s using Finset.induction_on with
  | empty => simp only [show factors ∅ = fun _ ↦ 1 by ext; simp [factors]]; exact analyticAt_const
  | @insert a s h ih =>
    rw [show factors (insert a s) = fun z ↦ (z-a) * factors s z from
      funext fun z ↦ Finset.prod_insert h]
    exact (analyticAt_id.sub analyticAt_const).mul ih

public lemma low_factors (v : ∀ a ∈ s, Real.exp (-A) ≤ dist z a) :
    Real.exp (-(s.card*A)) ≤ ‖factors s z‖ := by
  rw [factors,norm_prod,← mul_neg,Real.exp_nat_mul,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun a h ↦
    by simpa only [dist_eq_norm] using v a h

public lemma high_factors (l : k ≤ n) (b : ‖z‖ ≤ 3) (h : s ⊆ params n k) :
    ‖factors s z‖ ≤ Real.exp (s.card*5) := by
  rw [factors,norm_prod,Real.exp_nat_mul,← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a m ↦ ?_
  have t : ‖a‖ ≤ 2 := critical_bound (root_mem l (h m)) 0
  exact (norm_sub_le _ _).trans (by linarith [Real.add_one_le_exp 5])

public lemma split (l : k ≤ n) (h : s ⊆ params n k) (z : ℂ) :
    equation n k z = factors (params n k \ s) z * factors s z := by
  rw [product l,factors,factors,factors,Finset.prod_sdiff h]

public theorem outer_log (n k : ℕ) (v : ∀ z ∈ ball x R, z ∈ params n k → z ∈ s) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball x R) ∧
      ∀ z ∈ ball x R, ‖factors (params n k \ s) z‖ = Real.exp (f z).re := by
  have h : AnalyticOnNhd ℂ (factors (params n k \ s)) (ball x R) :=
    fun z _ ↦ factors_analytic _ _
  obtain ⟨f,a,_,e⟩ := h.exists_log (by
    intro z hz
    refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ sub_ne_zero.mpr ?_
    rintro rfl
    exact (Finset.mem_sdiff.mp hb).2 (v z hz (Finset.mem_sdiff.mp hb).1))
  exact ⟨f,a,fun z hz ↦ by rw [e _ hz,Complex.norm_exp]⟩

end
end MandelbrotArea.Periods.CenterCount
