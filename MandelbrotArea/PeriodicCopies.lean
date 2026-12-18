module

public import MandelbrotArea.PeriodicIndex
public import MandelbrotArea.AllSatellites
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform lower bound on the unsigned first mean of the traces

Each finite initial derivative is reproduced up to a common factor
after arbitrarily late critical returns. Thus the initial terms cannot
dominate the running maximum by an unbounded factor.
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Contraction.Carve

public theorem derivative_copies :
    ∃ C : ℝ, 0 < C ∧ ∀ c, InfiniteReturns c → ∀ m,
      ∃ᶠ n : ℕ in atTop, ‖(dyn c m)⁻¹‖ < C * ‖(dyn c n)⁻¹‖ := by
  obtain ⟨K,h,v⟩ := uniform_return
  refine ⟨2*K,by positivity,fun c s m ↦ ?_⟩
  have p := norm_pos_iff.mpr (s.nonzero m)
  have t : Continuous (fun z : ℂ ↦ ‖mulAt c (quad c z) m‖) :=
    (continuous_orbit m).snd.norm.comp (continuous_const.prodMk
      (show Continuous (quad c) by unfold quad; fun_prop))
  have u : ‖mulAt c (quad c 0) m‖ < 2 * ‖dyn c m‖ := by
    rw [show quad c 0 = c by simp [quad]]
    change ‖dyn c m‖ < _
    linarith
  obtain ⟨r,d,e⟩ := Metric.mem_nhds_iff.mp (t.continuousAt.eventually (gt_mem_nhds u))
  apply frequently_atTop.mpr
  intro b
  obtain ⟨i,l,a,g⟩ := frequently_atTop.mp (v c s r d) b
  refine ⟨m+(i+1),by omega,?_⟩
  have q : ‖mulAt c (quad c (critical i c)) m‖ < 2 * ‖dyn c m‖ :=
    e (mem_ball_zero_iff.mpr a)
  rw [norm_inv,norm_inv]
  have j := norm_pos_iff.mpr (s.nonzero (m+(i+1)))
  field_simp
  have w : dyn c (m+(i+1)) = mulAt c (quad c (critical i c)) m * dyn c (i+1) := by
    rw [show quad c (critical i c) = point c c (i+1) by
      rw [point,iterate_succ_apply',critical_eq]]
    exact NeutralCycle.weight_add c c m (i+1)
  rw [w,norm_mul]
  linarith only [mul_lt_mul_of_pos_right q (norm_pos_iff.mpr (s.nonzero (i+1))),
    mul_lt_mul_of_pos_left g p]

public lemma trace_ceiling (c : ℂ) (B : ℝ) (n : ℕ)
    (b : ∀ i < n, ‖(dyn c i)⁻¹‖ ≤ B) :
    n * ‖(dyn c n)⁻¹‖ ≤ (∑ j ∈ Finset.range n, ‖trace (j+1) c‖) * B := by
  have t := norm_sum_le (Finset.range n)
    (fun j ↦ trace (j+1) c * (dyn c (n-1-j))⁻¹)
  rw [← convolve,norm_mul,Complex.norm_natCast] at t
  rw [Finset.sum_mul]
  apply t.trans
  refine Finset.sum_le_sum ?_
  intro i m
  have h := Finset.mem_range.mp m
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (b _ (by omega)) (norm_nonneg _)

public lemma absolute_test {C t : ℝ} (p : 0 < C) (q : C*t ≤ 1) (r : t ≤ 1)
    (k : ∀ m, ∃ᶠ n : ℕ in atTop, ‖(dyn c m)⁻¹‖ < C * ‖(dyn c n)⁻¹‖) :
    ∃ᶠ n : ℕ in atTop, t*n < ∑ j ∈ Finset.range n, ‖trace (j+1) c‖ := by
  by_contra! h
  obtain ⟨N,w⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  obtain ⟨m,_,y⟩ := (Finset.range (N+1)).exists_max_image
    (fun i ↦ ‖(dyn c i)⁻¹‖) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let B := ‖(dyn c m)⁻¹‖
  have a : 0 ≤ B := norm_nonneg _
  have d (n : ℕ) (g : N ≤ n) (b : ∀ i < n, ‖(dyn c i)⁻¹‖ ≤ B) :
      ‖(dyn c n)⁻¹‖ ≤ t*B := by
    obtain ⟨l,x⟩ := w _ g
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast x)
    linarith only [trace_ceiling c B n b,mul_le_mul_of_nonneg_right l a]
  have b (n : ℕ) : ‖(dyn c n)⁻¹‖ ≤ B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_or_ge n N with u|u
      · exact y _ (Finset.mem_range.mpr (by omega))
      · exact (d _ u ih).trans (mul_le_of_le_one_left a r)
  obtain ⟨n,j,u⟩ := frequently_atTop.mp (k m) N
  change B < _ at u
  linarith only [u,mul_le_mul_of_nonneg_left (d n j (fun i _ ↦ b i)) p.le,
    mul_le_mul_of_nonneg_right q a]

public theorem absolute_means :
    ∃ t : ℝ, 0 < t ∧ ∀ c, InfiniteReturns c →
      ∃ᶠ n : ℕ in atTop, t*n < ∑ j ∈ Finset.range n, ‖trace (j+1) c‖ := by
  obtain ⟨C,p,v⟩ := derivative_copies
  refine ⟨1/(1+C),by positivity,fun c s ↦ absolute_test p ?_ ?_ (v c s)⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

end
end MandelbrotArea.Periods.Susceptibility
