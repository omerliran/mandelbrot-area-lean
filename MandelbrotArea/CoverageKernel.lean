module

public import MandelbrotArea.AreaDisks
public import MandelbrotArea.PointwiseSplit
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
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A necessary divergence test for the area inequality

Weight each component by the reciprocal of one plus the normalized
squared distance to its center. The inequality at arbitrarily large
cardinalities forces a fixed amount of weight outside every finite
set.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


variable {c : ℂ} {r : ℝ}

@[expose] public def influence (c : ℂ) (U : ↑components) : ℝ :=
  volume.real U.val / (volume.real U.val + dist c (central U).val ^ 2 * π)

public lemma positive (c : ℂ) (U : ↑components) : 0 < influence c U := by
  have p := component_area_pos U
  unfold influence
  positivity

public lemma crowded_diverges {ι : Type*} {w : ι → ℝ} {K : ℝ} (k : 0 < K)
    (h : ∃ᶠ n : ℕ in atTop, ∃ s : Finset ι, s.card = n ∧
      ∀ i ∈ s, 1/(K*n) ≤ w i) : ¬ Summable w := by
  classical
  intro a
  obtain ⟨s,t⟩ := summable_iff_vanishing_norm.mp a (1/(2*K)) (by positivity)
  obtain ⟨n,p,S,e,u⟩ := frequently_atTop.mp h (2*s.card+1)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have l : n ≤ 2*(S \ s).card := by
    have := Finset.card_le_card_sdiff_add_card (s := S) (t := s)
    omega
  have y : (n:ℝ) ≤ 2*((S \ s).card:ℝ) := by exact_mod_cast l
  have b : ∑ i ∈ S \ s, 1/(K*n) ≤ ∑ i ∈ S \ s, w i :=
    Finset.sum_le_sum fun _ hi ↦ u _ (Finset.mem_sdiff.mp hi).1
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at b
  have z := t (S \ s) Finset.sdiff_disjoint
  apply z.not_ge
  refine le_trans ?_ (b.trans (le_abs_self _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left y k.le]

public theorem divergence (h : Ample c) : ¬ Summable (influence c) := by
  obtain ⟨K,p,w⟩ := h
  apply crowded_diverges (by positivity : 0 < K+1)
  apply Eventually.frequently
  filter_upwards [w,eventually_ge_atTop 1] with n v k
  obtain ⟨s,e,t⟩ := v
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast k
  have pn : 0 < (n:ℝ) := by linarith
  refine ⟨s,e,fun U u ↦ ?_⟩
  have g := component_area_pos U
  rw [influence,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [t U u,mul_le_mul_of_nonneg_right n1 g.le]

end
end MandelbrotArea.Periods.Renorm.Landing
