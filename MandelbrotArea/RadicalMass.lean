module

public import MandelbrotArea.RadicalTuran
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
# Truncated absolute sums for the jets of the inverse products
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

open Finset
variable {f g : ℝ → ℝ}

public lemma triangle_sum (f g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), ∑ i ∈ range (k+1), f i*g (k-i) =
      ∑ i ∈ range (n+1), f i*∑ j ∈ range (n-i+1), g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i ↦ f i * g (n+1-i)) (n+1),
      sum_range_succ (fun i ↦ f i * ∑ j ∈ range (n+1-i+1), g j) (n+1)]
    rw [← add_assoc,← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      rw [show n+1-i=n-i+1 by have := mem_range.mp hi; omega,
        sum_range_succ _ (n-i+1),mul_add]
    · simp

@[expose] public def bulk (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), |jet f i| * ((1:ℝ)/40)^i

public lemma bulk_nonneg (f : ℝ → ℝ) (n : ℕ) : 0 ≤ bulk f n :=
  sum_nonneg fun _ _ ↦ by positivity

public lemma bulk_mono (f : ℝ → ℝ) : Monotone (bulk f) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [bulk,sum_range_succ _ (n+1)]
  exact le_add_of_nonneg_right (by positivity)

public lemma bulk_zero (f : ℝ → ℝ) : bulk f 0 = |f 0| := by simp [bulk,jet_zero]

public lemma bulk_const (a : ℝ) (n : ℕ) : bulk (fun _ ↦ a) n = |a| := by
  simp [bulk,jet_const,apply_ite (fun x : ℝ ↦ |x|),ite_mul]

public lemma bulk_congr (h : f =ᶠ[𝓝 0] g) (n : ℕ) : bulk f n = bulk g n := by
  simp only [bulk,jet_congr h]

public lemma bulk_add (h : AnalyticAt ℝ f 0) (e : AnalyticAt ℝ g 0) (n : ℕ) :
    bulk (fun s ↦ f s + g s) n ≤ bulk f n + bulk g n := by
  unfold bulk
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [jet_add h e,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

public lemma bulk_scale (h : AnalyticAt ℝ f 0) (k : ℝ) (n : ℕ) :
    bulk (fun s ↦ k * f s) n = |k| * bulk f n := by
  simp only [bulk,jet_scale h,abs_mul,mul_assoc,mul_sum]

public lemma bulk_next (h : AnalyticAt ℝ f 0) (n : ℕ) :
    bulk (fun s ↦ s * f s) (n+1) = bulk f n / 10 := by
  unfold bulk
  rw [sum_range_succ',jet_zero,zero_mul,abs_zero,zero_mul,add_zero,sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [jet_next h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),pow_succ]
  ring

public lemma bulk_triangle (h : AnalyticAt ℝ f 0) (e : AnalyticAt ℝ g 0) (n : ℕ) :
    bulk (fun s ↦ f s * g s) n ≤
      ∑ i ∈ range (n+1), |jet f i| * ((1:ℝ)/40)^i * bulk g (n-i) := by
  let u (i : ℕ) := |jet f i| * ((1:ℝ)/40)^i
  let v (i : ℕ) := |jet g i| * ((1:ℝ)/40)^i
  calc
    _ ≤ ∑ k ∈ range (n+1), ∑ i ∈ range (k+1), u i * v (k-i) := by
      refine sum_le_sum fun k _ ↦ ?_
      rw [jet_mul h e]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
      rw [sum_mul]
      refine sum_congr rfl fun i hi ↦ ?_
      unfold u v
      rw [abs_mul,mul_mul_mul_comm |jet f i|,← pow_add,
        Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := triangle_sum u v n

public lemma bulk_mul (h : AnalyticAt ℝ f 0) (e : AnalyticAt ℝ g 0) (n : ℕ) :
    bulk (fun s ↦ f s * g s) n ≤ bulk f n * bulk g n := by
  apply (bulk_triangle h e n).trans
  rw [bulk,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (bulk_mono g (Nat.sub_le _ _)) (by positivity)

public lemma bulk_square (h : AnalyticAt ℝ f 0) (e : f 0 = 0) (n : ℕ) :
    bulk (fun s ↦ f s * f s) (n+1) ≤ bulk f n * bulk f n := by
  apply (bulk_triangle h h (n+1)).trans
  rw [sum_range_succ,Nat.sub_self,bulk_zero,e,abs_zero,mul_zero,add_zero]
  conv_rhs => lhs; rw [bulk]
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases p : i = 0
  · simp [p,jet_zero,e]
  exact mul_le_mul_of_nonneg_left (bulk_mono f (by omega)) (by positivity)

end Radical

end
end MandelbrotArea.Rigidity.Segment
