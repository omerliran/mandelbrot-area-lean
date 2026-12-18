module

public import MandelbrotArea.RadicalMass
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
# Coefficient bounds uniform in the length and signs of the word
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

public lemma half_step (σ : ℕ → ℝ) (i n : ℕ) :
    bulk (half σ i) (n+1) ≤ bulk (delta σ i) n / 40 + bulk (half σ i) n ^ 2 := by
  have h := half_start σ i
  have d := delta_start σ i
  have a : AnalyticAt ℝ (fun s ↦ s*delta σ i s) 0 := analyticAt_id.mul d
  have b : AnalyticAt ℝ (fun s ↦ (1/4)*(s*delta σ i s)) 0 := analyticAt_const.mul a
  have e : AnalyticAt ℝ (fun s ↦ half σ i s * half σ i s) 0 := h.mul h
  rw [bulk_congr (half_germ σ i)]
  apply (bulk_add b e _).trans
  rw [bulk_scale a,bulk_next d,abs_of_pos (by norm_num : (0:ℝ) < 1/4),sq]
  exact add_le_add (by linarith) (bulk_square h (by simp [half,factor_zero]) n)

public lemma delta_base (p : Signs σ) (i : ℕ) :
    0 ≤ delta σ i 0 ∧ delta σ i 0 ≤ 2 := by
  cases i with
  | zero => norm_num [delta,scaled]
  | succ i => rcases p i with h|h <;> norm_num [delta,scaled,h]

public lemma delta_step (p : Signs σ) (i n : ℕ) :
    bulk (delta σ (i+1)) n ≤ delta σ (i+1) 0 + 2*bulk (half σ i) n := by
  have e : delta σ (i+1) = fun s ↦ delta σ (i+1) 0 + (2*σ i)*half σ i s := by
    ext s
    simp [delta,scaled,half,factor]
    ring
  have g : AnalyticAt ℝ (fun s ↦ (2*σ i)*half σ i s) 0 := analyticAt_const.mul (half_start σ i)
  conv_lhs => rw [e]
  apply (bulk_add analyticAt_const g _).trans_eq
  rw [bulk_const,bulk_scale (half_start σ i),abs_of_nonneg (delta_base p _).1]
  rcases p i with h|h <;> norm_num [h]

public lemma delta_init (σ : ℕ → ℝ) (n : ℕ) : bulk (delta σ 0) n = 1 := by
  rw [show delta σ 0 = fun _ ↦ 1 by ext; simp [delta,scaled],bulk_const,abs_one]

public lemma bulk_bounds (p : Signs σ) (i n : ℕ) :
    bulk (delta σ i) n ≤ 11/5 ∧ bulk (half σ i) n ≤ 1/10 := by
  induction n generalizing i with
  | zero =>
    rw [bulk_zero,bulk_zero,abs_of_nonneg (delta_base p _).1]
    have v := (delta_base p i).2
    constructor
    · linarith
    · norm_num [half,factor_zero]
  | succ n ih =>
    have a (j : ℕ) : bulk (half σ j) (n+1) ≤ 1/10 := by
      have y := pow_le_pow_left₀ (bulk_nonneg _ _) (ih j).2 2
      linarith only [half_step σ j n,y,(ih j).1]
    refine ⟨?_,a i⟩
    cases i with
    | zero => rw [delta_init]; norm_num
    | succ i =>
      linarith only [delta_step p i (n+1),(delta_base p (i+1)).2,a i]

public lemma half_sharp (p : Signs σ) (i n : ℕ) :
    bulk (half σ i) n ≤ bulk (delta σ i) n / 36 := by
  cases n with
  | zero =>
    rw [bulk_zero]
    simpa [half,factor_zero] using div_nonneg (bulk_nonneg (delta σ i) 0)
      (show (0:ℝ) ≤ 36 by norm_num)
  | succ n =>
    have h := mul_le_mul_of_nonneg_right (bulk_bounds p i n).2 (bulk_nonneg (half σ i) n)
    have v := bulk_mono (half σ i) (Nat.le_succ n)
    have u := bulk_mono (delta σ i) (Nat.le_succ n)
    nlinarith only [h,v,u,half_step σ i n]

public lemma scaled_bound (p : Signs σ) (i n : ℕ) : bulk (scaled σ i) n ≤ 6/5 := by
  cases i with
  | zero => rw [scaled,bulk_const]; norm_num
  | succ i =>
    have e : scaled σ (i+1) = fun s ↦ σ i + (-2*σ i)*half σ i s := by
      ext s
      simp only [scaled,half,factor]
      ring
    have g : AnalyticAt ℝ (fun s ↦ (-2*σ i)*half σ i s) 0 :=
      analyticAt_const.mul (half_start σ i)
    rw [e]
    apply (bulk_add analyticAt_const g _).trans
    rw [bulk_const,bulk_scale (half_start σ i)]
    rcases p i with h|h <;> norm_num [h] <;> linarith only [(bulk_bounds p i n).2]

@[expose] public def count (σ : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range q, delta σ i 0

public lemma count_nonneg (p : Signs σ) (q : ℕ) : 0 ≤ count σ q :=
  Finset.sum_nonneg fun _ _ ↦ (delta_base p _).1

public lemma count_one (p : Signs σ) (u : 0 < q) : 1 ≤ count σ q := by
  have h := Finset.single_le_sum (f := fun i ↦ delta σ i 0)
    (fun i _ ↦ (delta_base p i).1) (Finset.mem_range.mpr u)
  simpa [count,delta,scaled] using h

public lemma total_delta (p : Signs σ) (q n : ℕ) :
    (∑ i ∈ Finset.range q, bulk (delta σ i) n) ≤ 18/17 * count σ q := by
  have h (i : ℕ) : bulk (delta σ i) n ≤ delta σ i 0 +
      (if i=0 then 0 else 2*bulk (half σ (i-1)) n) := by
    cases i with
    | zero => simp [delta_init,show delta σ 0 0 = 1 by simp [delta,scaled]]
    | succ i => simpa using delta_step p i n
  have v : (∑ i ∈ Finset.range q, bulk (delta σ i) n) +
        (if q=0 then 0 else 2*bulk (half σ (q-1)) n) ≤
        count σ q + ∑ i ∈ Finset.range q, 2*bulk (half σ i) n := by
    induction q with
    | zero => simp [count]
    | succ q ih =>
      simp only [count,Finset.sum_range_succ,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at *
      linarith only [ih,h q]
  have w : (∑ i ∈ Finset.range q, 2*bulk (half σ i) n) ≤
      (∑ i ∈ Finset.range q, bulk (delta σ i) n)/18 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ by linarith only [half_sharp p i n]
  have y : 0 ≤ (if q=0 then 0 else 2*bulk (half σ (q-1)) n) := by
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (bulk_nonneg _ _)
  linarith only [v,w,y]

end Radical

end
end MandelbrotArea.Rigidity.Segment
