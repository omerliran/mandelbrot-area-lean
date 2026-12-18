module

public import MandelbrotArea.RadicalCoverage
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
# Taylor coefficients after dilation by four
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
@[expose] public def coeff (f : ℝ → ℝ) (n : ℕ) : ℝ := iteratedDeriv n f 0 / n.factorial

variable {f g : ℝ → ℝ} {n k : ℕ}

public lemma coeff_congr (h : f =ᶠ[𝓝 0] g) (n : ℕ) : coeff f n = coeff g n := by
  unfold coeff
  rw [h.iteratedDeriv_eq n]

public lemma coeff_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    coeff (fun z ↦ f z + g z) n = coeff f n + coeff g n := by
  unfold coeff
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

public lemma coeff_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    coeff (fun z ↦ f z * g z) n =
      ∑ i ∈ range (n + 1), coeff f i * coeff g (n - i) := by
  unfold coeff
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have h : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← div_eq_mul_inv, div_mul_div_comm, div_eq_div_iff]
  · conv_rhs => rw [← h]
    ring
  · exact_mod_cast (Nat.factorial_pos n).ne'
  · exact_mod_cast (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (n - i))).ne'

public lemma coeff_shift (hf : AnalyticAt ℝ f 0) (k n : ℕ) :
    coeff (fun z ↦ z ^ k * f z) n = if k ≤ n then coeff f (n - k) else 0 := by
  rw [coeff_mul (by fun_prop) hf]
  have mono (i : ℕ) : coeff (fun z ↦ z ^ k) i = if i = k then 1 else 0 := by
    unfold coeff
    rw [iteratedDeriv_fun_pow_zero]
    split
    · subst i
      exact div_self (by exact_mod_cast (Nat.factorial_pos k).ne')
    · simp
  simp [mono, ite_mul]


@[expose] public def jet (f : ℝ → ℝ) (n : ℕ) : ℝ := 4^n * coeff f n

public lemma jet_zero (f : ℝ → ℝ) : jet f 0 = f 0 := by simp [jet,coeff]

public lemma jet_const (z : ℝ) (n : ℕ) :
    jet (fun _ ↦ z) n = if n = 0 then z else 0 := by
  cases n with
  | zero => simp [jet_zero]
  | succ n => simp [jet,coeff,iteratedDeriv_succ',deriv_const' z]

public lemma jet_congr (h : f =ᶠ[𝓝 0] g) (n : ℕ) : jet f n = jet g n := by
  rw [jet,jet,coeff_congr h]

public lemma jet_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    jet (fun z ↦ f z + g z) n = jet f n + jet g n := by
  simp only [jet,coeff_add hf hg,mul_add]

public lemma jet_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    jet (fun z ↦ f z - g z) n = jet f n - jet g n := by
  unfold jet coeff
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,sub_div,mul_sub]

public lemma jet_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    jet (fun z ↦ f z * g z) n =
      ∑ i ∈ range (n + 1), jet f i * jet g (n - i) := by
  unfold jet
  rw [coeff_mul hf hg,Finset.mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_mul_mul_comm (4^i),← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

public lemma jet_scale (hf : AnalyticAt ℝ f 0) (s : ℝ) (n : ℕ) :
    jet (fun z ↦ s*f z) n = s*jet f n := by
  rw [jet_mul analyticAt_const hf]
  simp [jet_const,ite_mul]

public lemma jet_next (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    jet (fun z ↦ z*f z) (n+1) = 4*jet f n := by
  have g := coeff_shift hf 1 (n+1)
  simp only [pow_one,ite_eq_left (show 1 ≤ n+1 by omega),Nat.add_sub_cancel] at g
  rw [jet,g,jet,pow_succ]
  ring

public lemma positive_iff : positiveJet f 0 ↔ ∀ n, 0 ≤ jet f n := by
  apply forall_congr'
  intro n
  rw [jet,coeff,mul_nonneg_iff_of_pos_left (by positivity),
    div_eq_mul_inv,mul_nonneg_iff_of_pos_right (by positivity)]

end Radical

end
end MandelbrotArea.Rigidity.Segment
