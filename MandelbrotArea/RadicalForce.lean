module

public import MandelbrotArea.RadicalMajorant
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The logarithmic derivative of each inverse factor
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

@[expose] public def force (σ : ℕ → ℝ) (i : ℕ) (s : ℝ) :=
  (delta σ i s + s*deriv (delta σ i) s) / factor σ i s

public lemma force_zero (σ : ℕ → ℝ) (i : ℕ) : force σ i 0 = delta σ i 0 := by
  simp [force,factor_zero]

public lemma force_start (σ : ℕ → ℝ) (i : ℕ) : AnalyticAt ℝ (force σ i) 0 :=
  ((delta_start σ i).add (analyticAt_id.mul (delta_start σ i).deriv)).div
    (factor_start σ i).1 (by simp [factor_zero])

public lemma force_relation (σ : ℕ → ℝ) (i : ℕ) :
    force σ i =ᶠ[𝓝 0] fun s ↦ delta σ i s + s*(deriv (delta σ i) s +
      delta σ i s * force σ i s) := by
  filter_upwards [(factor_start σ i).1.continuousAt.eventually_ne
    (show factor σ i 0 ≠ 0 by simp [factor_zero])] with s hs
  unfold force
  field_simp
  rw [show factor σ i s = 1-s*delta σ i s by unfold factor delta; ring]
  ring

public lemma factor_derivative (σ : ℕ → ℝ) (i : ℕ) {s : ℝ} (h : factor σ i s ≠ 0)
    (g : DifferentiableAt ℝ (delta σ i) s) :
    HasDerivAt (factor σ i) (-force σ i s * factor σ i s) s := by
  have e : factor σ i = fun t ↦ 1-t*delta σ i t := by ext; unfold factor delta; ring
  have y := ((hasDerivAt_id' s).mul g.hasDerivAt).const_sub (1:ℝ)
  simp only [one_mul] at y
  rw [force,neg_mul,div_mul_cancel₀ _ h,e]
  exact y

public lemma rate_eq (p : Signs σ) (i : ℕ) :
    deriv (delta σ (i+1)) =ᶠ[𝓝 0] fun s ↦
      (1/2)*(scaled σ (i+1) s * force σ i s) := by
  have h : 0 < factor σ i 0 := by simp [factor_zero]
  filter_upwards [(factor_start σ i).1.continuousAt.eventually (lt_mem_nhds h),
    (delta_start σ i).eventually_analyticAt] with s hs hd
  change 0 < factor σ i s at hs
  have f := factor_derivative σ i hs.ne' hd.differentiableAt
  have g := (((f.sqrt hs.ne').const_mul (σ i)).const_sub (1:ℝ)).deriv
  change deriv (delta σ (i+1)) s = _ at g
  rw [g]
  change _ = 1/2 * (σ i * √(factor σ i s) * force σ i s)
  have k := Real.sqrt_pos.mpr hs
  field_simp
  rcases p i with m|m <;> rw [m] <;> nlinarith [congrArg (fun x ↦ x*force σ i s)
    (Real.sq_sqrt hs.le)]

public lemma force_bulk (p : Signs σ) (i n : ℕ) :
    78 * bulk (force σ i) n ≤ 100 * bulk (delta σ i) n + 10 * bulk (deriv (delta σ i)) n := by
  have h := delta_start σ i
  have g := force_start σ i
  have a : AnalyticAt ℝ (fun s ↦ delta σ i s * force σ i s) 0 := h.mul g
  have b : AnalyticAt ℝ (fun s ↦ deriv (delta σ i) s + delta σ i s * force σ i s) 0 :=
    h.deriv.add a
  have d : AnalyticAt ℝ (fun s ↦ s*(deriv (delta σ i) s + delta σ i s * force σ i s)) 0 :=
    analyticAt_id.mul b
  have w : bulk (force σ i) n ≤ bulk (delta σ i) n +
      bulk (fun s ↦ s*(deriv (delta σ i) s + delta σ i s * force σ i s)) n := by
    rw [bulk_congr (force_relation σ i)]
    exact bulk_add h d n
  have x := (bulk_mono _ (Nat.le_succ n)).trans_eq (bulk_next b n)
  have y := (bulk_mul h g n).trans (mul_le_mul_of_nonneg_right (bulk_bounds p i n).1
    (bulk_nonneg _ _))
  linarith only [w,x,y,bulk_add h.deriv a n]

public lemma rate_bulk (p : Signs σ) (i n : ℕ) :
    bulk (deriv (delta σ (i+1))) n ≤ 3/5*bulk (force σ i) n := by
  have h := (factor_start σ (i+1)).2
  have g := force_start σ i
  have v : AnalyticAt ℝ (fun s ↦ scaled σ (i+1) s * force σ i s) 0 := h.mul g
  rw [bulk_congr (rate_eq p i),bulk_scale v,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have y := (bulk_mul h g n).trans (mul_le_mul_of_nonneg_right (scaled_bound p _ n)
    (bulk_nonneg _ _))
  linarith only [y]

public lemma force_total (p : Signs σ) (q n : ℕ) :
    (∑ i ∈ Finset.range q, bulk (force σ i) n) ≤ 3/2*count σ q := by
  have g : (∑ i ∈ Finset.range q, bulk (deriv (delta σ i)) n) ≤
      3/5 * ∑ i ∈ Finset.range q, bulk (force σ i) n := by
    have h : (∑ i ∈ Finset.range (q+1), bulk (deriv (delta σ i)) n) ≤
        3/5 * ∑ i ∈ Finset.range q, bulk (force σ i) n := by
      rw [Finset.sum_range_succ',show delta σ 0 = fun _ ↦ 1 by ext; simp [delta,scaled],
        deriv_const' (1:ℝ),bulk_const,abs_zero,add_zero,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ rate_bulk p i n
    rw [Finset.sum_range_succ] at h
    exact (le_add_of_nonneg_right (bulk_nonneg _ _)).trans h
  have f := Finset.sum_le_sum (s := Finset.range q) (fun i _ ↦ force_bulk p i n)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at f
  linarith only [g,f,total_delta p q n,count_nonneg p q]

end Radical

end
end MandelbrotArea.Rigidity.Segment
