module

public import MandelbrotArea.RadicalForce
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
# A differential recurrence and a bound on its nonconstant part
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

@[expose] public def total (σ : ℕ → ℝ) (q : ℕ) (s : ℝ) :=
  ∑ i ∈ Finset.range q, force σ i s

public lemma total_zero (σ : ℕ → ℝ) (q : ℕ) : total σ q 0 = count σ q := by
  simp only [total,force_zero,count]

public lemma total_succ (σ : ℕ → ℝ) (q : ℕ) :
    total σ (q+1) = fun s ↦ total σ q s + force σ q s := by
  ext s
  exact Finset.sum_range_succ _ _

public lemma total_start (σ : ℕ → ℝ) (q : ℕ) : AnalyticAt ℝ (total σ q) 0 := by
  induction q with
  | zero =>
    rw [show total σ 0 = fun _ ↦ 0 by ext; simp [total]]
    exact analyticAt_const
  | succ q ih => rw [total_succ]; exact ih.add (force_start _ _)

public lemma total_bulk (p : Signs σ) (q n : ℕ) : bulk (total σ q) n ≤ 3/2*count σ q := by
  refine le_trans ?_ (force_total p q n)
  induction q with
  | zero =>
    rw [show total σ 0 = fun _ ↦ 0 by ext; simp [total]]
    simp [bulk_const]
  | succ q ih =>
    rw [total_succ,Finset.sum_range_succ]
    exact (bulk_add (total_start _ _) (force_start _ _) n).trans (add_le_add_left ih _)

public lemma total_tail (p : Signs σ) (q n : ℕ) :
    (∑ i ∈ Finset.range n, |jet (total σ q) (i+1)| * ((1:ℝ)/40)^(i+1)) ≤
      count σ q / 2 := by
  have h := total_bulk p q n
  rw [bulk,Finset.sum_range_succ',jet_zero,total_zero,abs_of_nonneg (count_nonneg p _),
    pow_zero,mul_one] at h
  linarith

public lemma product_derivative (σ : ℕ → ℝ) (q : ℕ) : ∀ᶠ s in 𝓝 0,
    HasDerivAt (product σ q) (-total σ q s * product σ q s) s := by
  induction q with
  | zero =>
    filter_upwards with s
    rw [show product σ 0 = fun _ ↦ 1 by ext; simp [product]]
    simpa [total] using hasDerivAt_const s (1:ℝ)
  | succ q ih =>
    filter_upwards [ih,(factor_start σ q).1.continuousAt.eventually_ne
      (show factor σ q 0 ≠ 0 by simp [factor_zero]),(delta_start σ q).eventually_analyticAt]
      with s hs h e
    have y := hs.mul (factor_derivative σ q h e.differentiableAt)
    have g : product σ (q+1) = fun t ↦ product σ q t * factor σ q t := by
      ext t
      exact Finset.prod_range_succ _ _
    rw [g,total_succ]
    convert y using 1
    ring

public lemma inv_derivative (σ : ℕ → ℝ) (q : ℕ) : deriv (invProd σ q) =ᶠ[𝓝 0]
    fun s ↦ total σ q s * invProd σ q s := by
  filter_upwards [product_derivative σ q,(product_start σ q).continuousAt.eventually_ne
    (show product σ q 0 ≠ 0 by simp [product_zero])] with s h e
  refine (h.inv e).deriv.trans ?_
  unfold invProd
  field_simp

public lemma jet_deriv (f : ℝ → ℝ) (n : ℕ) :
    4*jet (deriv f) n = (n+1:ℝ)*jet f (n+1) := by
  simp only [jet,coeff,← iteratedDeriv_succ',Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one,pow_succ]
  field_simp

public theorem newton (σ : ℕ → ℝ) (q n : ℕ) :
    (n+1:ℝ)*jet (invProd σ q) (n+1) = 4*(count σ q*jet (invProd σ q) n +
      ∑ i ∈ Finset.range n, jet (total σ q) (i+1)*jet (invProd σ q) (n-(i+1))) := by
  rw [← jet_deriv,jet_congr (inv_derivative _ _),jet_mul (total_start _ _) (inv_start _ _),
    Finset.sum_range_succ',jet_zero,total_zero,Nat.sub_zero,add_comm]

end Radical

end
end MandelbrotArea.Rigidity.Segment
