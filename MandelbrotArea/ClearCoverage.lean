module

public import MandelbrotArea.ClearCore
public import MandelbrotArea.FiniteTransversality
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
# A complex coverage test with no chosen charts

The assumptions concern a returning continuum, the critical orbit
and its derivatives. No multiplier branch, parameter derivative or
lower bound on a complex sum is required by the family theorem.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Clear
noncomputable section


variable {c z y : ℂ} {g : ℂ → ℂ} {n q i : ℕ} {R r : ℝ} {K U V : Set ℂ}

open SummableOrbit
variable {A : ℕ → ℝ}

namespace Core
variable (h : Core c n R K)
include h

public theorem inverse : InverseRadius c n (3*R) := by
  obtain ⟨g,l⟩ := h.lifted
  let u : ℂ → ℂ := fun w ↦ (w-critical n c)/(4*R:ℂ)
  have p := h.pos
  have k : (4*R:ℂ) ≠ 0 := by exact_mod_cast l.pos.ne'
  refine ⟨by linarith [h.final_bound],g ∘ u,by simp [u,l.mark],fun z hz ↦ ?_⟩
  have m : u z ∈ disk := by
    apply mem_ball_zero_iff.mpr
    unfold u
    rw [norm_div,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num,Complex.norm_real,
      Real.norm_of_nonneg p.le,div_lt_one (by positivity)]
    exact (norm_sub_le _ _).trans_lt (by linarith [mem_ball_zero_iff.mp hz,h.final_bound])
  refine ⟨?_,(l.ana _ m).comp (show AnalyticAt ℂ u z from (analyticAt_id.sub analyticAt_const).div_const)⟩
  rw [comp_apply,l.solves _ m,target]
  unfold u
  push_cast
  rw [mul_div_cancel₀ _ k,add_sub_cancel]

public theorem center (e : c ∈ exceptional)
    (d : 4096*‖critical n c‖*weights c n^2 < 2*R*‖∑ i ∈ Finset.range (n+1), (dyn c i)⁻¹‖^2) :
    ∃ C : ↑components, period C = n+1 ∧ score c C ≤ 4608^2 := by
  have v : Deep c n (3*R-‖critical n c‖) := (deep_iff (live e n)).mpr
    (d.trans_le (mul_le_mul_of_nonneg_right (by linarith [h.final_bound]) (sq_nonneg _)))
  obtain ⟨C,t,_,s⟩ := h.inverse.find v (fun z ↦ e.2 (centers_subset ⟨n,z⟩))
  exact ⟨C,t,s.trans (pow_le_pow_left₀ (by positivity) (by linarith [h.multiplier]) _)⟩

public lemma final_small (e : c ∈ exceptional) (d : Dominated A c (n+1)) :
    ‖critical n c‖ ≤ 8 * A n := by
  have k := d n (by omega)
  rw [norm_inv] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 8))
  rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (live e n)),mul_comm]
  exact h.size _ h.final_mem

end Core

public lemma total (s : Summable A) (p : ∀ i, 0 ≤ A i) (h : Dominated A c (n+1)) :
    weights c n ≤ ∑' i, A i := by
  unfold weights
  exact (Finset.sum_le_sum (fun i hi ↦ by
    rw [← norm_inv]; exact h _ (Finset.mem_range.mp hi))).trans (s.sum_le_tsum _ (fun i _ ↦ p i))

public theorem family (s : Summable A) (p : ∀ i, 0 ≤ A i) (a : 0 < R) :
    ∃ N, ∀ c ∈ exceptional, ∀ n ≥ N, Dominated A c (n+1) → ∀ K, Core c n R K →
      ∃ C : ↑components, period C = n+1 ∧ score c C ≤ 4608^2 := by
  obtain ⟨d,v,F,f⟩ := uniform s p
  have l := ((s.tendsto_atTop_zero.const_mul 8).const_mul 4096).mul_const ((∑' i, A i)^2)
  rw [mul_zero,mul_zero,zero_mul] at l
  obtain ⟨G,g⟩ := eventually_atTop.1 (l.eventually_lt_const (show 0 < 2*R*d^2 by positivity))
  refine ⟨max F G,fun c e n t m K h ↦ h.center e ?_⟩
  have z := f c e (n+1) (by omega) m
  have nn : 0 ≤ weights c n := by unfold weights; positivity
  have u := mul_le_mul_of_nonneg_left (h.final_small e m) (by norm_num : (0:ℝ) ≤ 4096)
  exact (mul_le_mul u (pow_le_pow_left₀ nn (total s p m) 2) (sq_nonneg _) ((by positivity : (0:ℝ) ≤ 4096*‖critical n c‖).trans u)).trans_lt
      ((g n (by omega)).trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.le z 2)
        (by positivity)))

end
end MandelbrotArea.Periods.Renorm.Clear
