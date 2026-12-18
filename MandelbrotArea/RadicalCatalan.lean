module

public import MandelbrotArea.RadicalExtract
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
# A Catalan recurrence for the inverse products
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

@[expose] public def delta (σ : ℕ → ℝ) (i : ℕ) (s : ℝ) := 1 - scaled σ i s

@[expose] public def half (σ : ℕ → ℝ) (i : ℕ) (s : ℝ) := (1 - √(factor σ i s))/2

@[expose] public def invProd (σ : ℕ → ℝ) (i : ℕ) (s : ℝ) := (product σ i s)⁻¹

public lemma factor_zero (σ : ℕ → ℝ) (i : ℕ) : factor σ i 0 = 1 := by simp [factor]

public lemma product_zero (σ : ℕ → ℝ) (i : ℕ) : product σ i 0 = 1 := by
  simp [product,factor_zero]

public lemma factor_start (σ : ℕ → ℝ) (i : ℕ) :
    AnalyticAt ℝ (factor σ i) 0 ∧ AnalyticAt ℝ (scaled σ i) 0 := by
  suffices h : AnalyticAt ℝ (scaled σ i) 0 from
    ⟨(analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul h),h⟩
  induction i with
  | zero => rw [scaled]; exact analyticAt_const
  | succ i ih =>
    have y : AnalyticAt ℝ (factor σ i) 0 :=
      (analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul ih)
    rw [scaled]
    exact analyticAt_const.mul (sqrt_analytic y (by simp))

public lemma delta_start (σ : ℕ → ℝ) (i : ℕ) : AnalyticAt ℝ (delta σ i) 0 :=
  analyticAt_const.sub (factor_start σ i).2

public lemma half_start (σ : ℕ → ℝ) (i : ℕ) : AnalyticAt ℝ (half σ i) 0 :=
  (analyticAt_const.sub (sqrt_analytic (factor_start σ i).1 (by simp [factor_zero]))).div_const

public lemma product_start (σ : ℕ → ℝ) (i : ℕ) : AnalyticAt ℝ (product σ i) 0 :=
  Finset.analyticAt_fun_prod _ fun j _ ↦ (factor_start σ j).1

public lemma inv_start (σ : ℕ → ℝ) (i : ℕ) : AnalyticAt ℝ (invProd σ i) 0 :=
  (product_start σ i).inv (by simp [product_zero])

public lemma half_germ (σ : ℕ → ℝ) (i : ℕ) :
    half σ i =ᶠ[𝓝 0] fun s ↦ (1/4)*(s * delta σ i s) + half σ i s * half σ i s := by
  have h : 0 < factor σ i 0 := by simp [factor_zero]
  filter_upwards [(factor_start σ i).1.continuousAt.eventually (lt_mem_nhds h)] with s hs
  have e := Real.sq_sqrt (le_of_lt (show 0 < factor σ i s from hs))
  unfold half delta
  unfold factor at *
  nlinarith

public lemma inv_germ (σ : ℕ → ℝ) (i : ℕ) :
    invProd σ (i+1) =ᶠ[𝓝 0] fun s ↦ invProd σ i s + s*(delta σ i s * invProd σ (i+1) s) := by
  have h : product σ (i+1) 0 ≠ 0 := by simp [product_zero]
  filter_upwards [(product_start σ (i+1)).continuousAt.eventually_ne h] with s hs
  have e : product σ (i+1) s = product σ i s * factor σ i s := Finset.prod_range_succ _ _
  rw [e] at hs
  obtain ⟨hp,hf⟩ := mul_ne_zero_iff.mp hs
  simp only [invProd,e]
  field_simp
  unfold factor delta
  ring

public lemma half_zero (σ : ℕ → ℝ) (i : ℕ) : jet (half σ i) 0 = 0 := by
  simp [jet_zero,half,factor_zero]

public lemma half_succ (σ : ℕ → ℝ) (i n : ℕ) :
    jet (half σ i) (n+1) = jet (delta σ i) n +
      ∑ k ∈ Finset.range n, jet (half σ i) (k+1) * jet (half σ i) (n-k) := by
  have h := half_start σ i
  have d := delta_start σ i
  have e : AnalyticAt ℝ (fun s ↦ s * delta σ i s) 0 := analyticAt_id.mul d
  have f : AnalyticAt ℝ (fun s ↦ (1/4)*(s * delta σ i s)) 0 := analyticAt_const.mul e
  have g : AnalyticAt ℝ (fun s ↦ half σ i s * half σ i s) 0 := h.mul h
  rw [jet_congr (half_germ σ i),jet_add f g,
    jet_scale e,jet_next d,jet_mul h h,Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Nat.add_sub_add_right,Nat.sub_self,half_zero,mul_zero,zero_mul,add_zero]
  ring

public lemma delta_succ (σ : ℕ → ℝ) (i n : ℕ) :
    jet (delta σ (i+1)) n = (if n=0 then 1-σ i else 0)+2*σ i*jet (half σ i) n := by
  have h : delta σ (i+1) = fun s ↦ (1-σ i)+(2*σ i)*half σ i s := by
    ext s
    simp only [delta,scaled,half,factor]
    ring
  have g : AnalyticAt ℝ (fun s ↦ (2*σ i)*half σ i s) 0 := analyticAt_const.mul (half_start σ i)
  rw [h,jet_add (analyticAt_const (v := 1-σ i)) g,jet_const,
    jet_scale (half_start σ i)]

public lemma inv_succ (σ : ℕ → ℝ) (i n : ℕ) :
    jet (invProd σ (i+1)) (n+1) = jet (invProd σ i) (n+1) +
      4*∑ k ∈ Finset.range (n+1), jet (delta σ i) k * jet (invProd σ (i+1)) (n-k) := by
  have d := delta_start σ i
  have p := inv_start σ (i+1)
  have g : AnalyticAt ℝ (fun s ↦ delta σ i s * invProd σ (i+1) s) 0 := d.mul p
  have h : AnalyticAt ℝ (fun s ↦ s * (delta σ i s * invProd σ (i+1) s)) 0 := analyticAt_id.mul g
  rw [jet_congr (inv_germ σ i),jet_add (inv_start σ i) h,
    jet_next g,jet_mul d p]

end Radical

end
end MandelbrotArea.Rigidity.Segment
