module

public import MandelbrotArea.UnboundedMultipliers
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform expansion time near a strictly preperiodic parameter

Keep the orbit in a fixed annulus about zero. A limiting argument
gives a common time bound for a derivative gain of at least two.
Repeatedly restarting at a successful time gives exponential
expansion on every finite segment in the annulus.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}

@[expose] public def Stays (c x : ℂ) (δ : ℝ) (n : ℕ) :=
  ∀ i < n, δ ≤ ‖point c x i‖ ∧ ‖point c x i‖ ≤ 2

@[expose] public def Block (c : ℂ) (δ : ℝ) (n : ℕ) :=
  ∀ x, Stays c x δ n → ∃ k, 0 < k ∧ k ≤ n ∧ 2 < ‖mulAt c x k‖

public theorem Active.block (h : Active c P) (a : 0 < δ) :
    ∃ n, 0 < n ∧ ∀ᶠ z in 𝓝 c, Block z δ n := by
  by_contra! t
  have v (i : ℕ) : ∃ z ∈ ball c (1/((i:ℝ)+1)), ∃ x, Stays z x δ (i+1) ∧
      ∀ k, 0 < k → k ≤ i+1 → ‖mulAt z x k‖ ≤ 2 := by
    obtain ⟨z,g,d⟩ := ((t (i+1) (Nat.succ_pos _)).and_eventually
      (eventually_mem_set.mpr (ball_mem_nhds c (show 0 < 1/((i:ℝ)+1) by positivity)))).exists
    unfold Block at g
    push Not at g
    exact ⟨z,d,g⟩
  choose z p w s b using v
  have lim : Tendsto z atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ (mem_ball.mp (p i)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨y,_,φ,k,u⟩ := (isCompact_closedBall (0:ℂ) 2).tendsto_subseq (x := w)
    (fun i ↦ mem_closedBall_zero_iff.mpr (s i 0 (Nat.succ_pos _)).2)
  have m := (lim.comp k.tendsto_atTop).prodMk_nhds u
  have both (j) : δ ≤ ‖point c y j‖ ∧ ‖point c y j‖ ≤ 2 := by
    have v := ((point_continuous j).norm.tendsto _).comp m
    refine ⟨ge_of_tendsto v ?_,le_of_tendsto v ?_⟩
    · filter_upwards [k.tendsto_atTop.eventually (eventually_ge_atTop j)] with i hi
      exact (s _ j (Nat.lt_succ_of_le hi)).1
    · filter_upwards [k.tendsto_atTop.eventually (eventually_ge_atTop j)] with i hi
      exact (s _ j (Nat.lt_succ_of_le hi)).2
  obtain ⟨j,d⟩ := h.unbounded (fun i ↦ (both i).2)
    (fun i ↦ norm_pos_iff.mp (a.trans_le (both i).1)) 2
  have l : 0 < j := by
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e,mulAt,orbit] at d
  apply d.not_ge
  apply le_of_tendsto (((weight_continuous j).norm.tendsto _).comp m)
  filter_upwards [k.tendsto_atTop.eventually (eventually_ge_atTop j)] with i hi
  exact b (φ i) j l (by omega)

public lemma Stays.first (h : Stays c x δ n) (l : i ≤ n) : Stays c x δ i :=
  fun j t ↦ h j (t.trans_le l)

public lemma Stays.rest (h : Stays c x δ n) (i : ℕ) :
    Stays c (point c x i) δ (n-i) := by
  intro j t
  unfold point
  rw [← iterate_add_apply]
  exact h _ (by omega)

public lemma Stays.lower (h : Stays c x δ n) (b : 0 < δ) :
    (min 1 (2*δ))^n ≤ ‖mulAt c x n‖ := by
  induction n with
  | zero => simp [mulAt,orbit]
  | succ n ih =>
    rw [pow_succ',mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact mul_le_mul ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (h n (by omega)).1 (by norm_num)))
        (ih (h.first (by omega))) (by positivity) (by positivity)

public lemma Block.exp (t : Block c δ q) (p : 0 < δ) {b : ℝ} (u : 1 < b)
    (w : b^q ≤ 2) (h : Stays c x δ n) :
    ((min 1 (2*δ))^q/2)*b^n ≤ ‖mulAt c x n‖ := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases l : n ≤ q
    · have a := (pow_le_pow_right₀ u.le l).trans w
      have k := pow_le_pow_of_le_one (by positivity : 0 ≤ min 1 (2*δ)) (min_le_left _ _) l
      exact le_trans (mul_le_mul_of_nonneg_left a (by positivity)) (by
        rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
        exact k.trans (h.lower p))
    obtain ⟨i,m,v,a⟩ := t x (h.first (by omega))
    have k := ih (n-i) (by omega) (h.rest i)
    have y := (pow_le_pow_right₀ u.le v).trans (w.trans a.le)
    have d := mul_le_mul k y (by positivity) (norm_nonneg _)
    rw [mul_assoc,← pow_add,← norm_mul,← NeutralCycle.weight_add,
      Nat.sub_add_cancel (by omega : i ≤ n)] at d
    exact d

public theorem Active.exp (h : Active c P) (a : 0 < δ) :
    ∃ b A : ℝ, 1 < b ∧ 0 < A ∧ ∀ᶠ z in 𝓝 c, ∀ x n, Stays z x δ n →
      A*b^n ≤ ‖mulAt z x n‖ := by
  obtain ⟨q,_,t⟩ := h.block a
  have l : Tendsto (fun t : ℝ ↦ t^q) (𝓝[>] 1) (𝓝 1) := by
    simpa only [one_pow] using (show Tendsto (fun t : ℝ ↦ t^q) (𝓝[>] 1) (𝓝 ((1:ℝ)^q)) from
      (continuous_id.pow q).continuousAt.continuousWithinAt)
  obtain ⟨b,u,k⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b from self_mem_nhdsWithin).and
    (l.eventually_lt_const (by norm_num : (1:ℝ) < 2))).exists
  refine ⟨b,(min 1 (2*δ))^q/2,u,by positivity,?_⟩
  filter_upwards [t] with z v x n s using v.exp a u k.le s

public theorem finite_exp (h : ReturnJet.finiteCritical c) (v : c ∉ centers) (a : 0 < δ) :
    ∃ b A : ℝ, 1 < b ∧ 0 < A ∧ ∀ᶠ z in 𝓝 c, ∀ x n, Stays z x δ n →
      A*b^n ≤ ‖mulAt z x n‖ :=
  (finite_active h v).exp a

end
end MandelbrotArea.Periods.Renorm.Expansion
