module

public import MandelbrotArea.RadicalScale
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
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
# Positive analytic radicands on the normalized real interval
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

@[expose] public def scaled (σ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | i+1 => fun s ↦ σ i * √(1 - s + s * scaled σ i s)

@[expose] public def factor (σ : ℕ → ℝ) (i : ℕ) (s : ℝ) := 1 - s + s * scaled σ i s

@[expose] public def product (σ : ℕ → ℝ) (q : ℕ) (s : ℝ) :=
  ∏ i ∈ Finset.range q, factor σ i s

@[expose] public def adjusted (a : ℝ) (q : ℕ) (s : ℝ) :=
  (1-s/coord a) / product (word a q) q s

public lemma scaled_eq (h : 0 < s) (σ : ℕ → ℝ) (n : ℕ) :
    scaled σ n s = s * pull σ n (par s) := by
  induction n with
  | zero => simp [scaled,pull]
  | succ i ih =>
    have v : 1-s+s*(s*pull σ i (par s)) = s^2*(pull σ i (par s)-par s) := by
      unfold par
      field_simp
      ring
    simp only [scaled,pull,ih,v,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.le]
    ring

public lemma factor_eq (h : 0 < s) (σ : ℕ → ℝ) (i : ℕ) :
    factor σ i s = s^2*(pull σ i (par s)-par s) := by
  rw [factor,scaled_eq h,par]
  field_simp
  ring

public lemma factor_pos (p : Hit a q) (e : s ∈ Ico 0 (coord a)) (l : i < q) :
    0 < factor (word a q) i s := by
  rcases e.1.eq_or_lt with g|g
  · simp [← g,factor]
  rw [factor_eq g]
  exact mul_pos (sq_pos_of_pos g) (sub_pos.mpr (full p (before (nonpositive p) g e.2) i l))

public lemma product_pos (p : Hit a q) (e : s ∈ Ico 0 (coord a)) :
    0 < product (word a q) q s :=
  Finset.prod_pos fun _ u ↦ factor_pos p e (Finset.mem_range.mp u)

public lemma sqrt_analytic {f : ℝ → ℝ} (h : AnalyticAt ℝ f s) (g : 0 < f s) :
    AnalyticAt ℝ (fun x ↦ √(f x)) s := by
  refine ((h.log g).mul (analyticAt_const (v := (1/2:ℝ)))).rexp.congr ?_
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds g)] with x hx
  exact (Real.sqrt_eq_rpow (f x) |>.trans (Real.rpow_def_of_pos hx _)).symm

public lemma factor_analytic (p : Hit a q) (u : s ∈ Ico 0 (coord a)) (l : i < q) :
    AnalyticAt ℝ (factor (word a q) i) s := by
  have h : AnalyticAt ℝ (scaled (word a q) i) s := by
    induction i with
    | zero => rw [scaled]; exact analyticAt_const
    | succ i ih =>
      have x := ih (by omega)
      have y : AnalyticAt ℝ (factor (word a q) i) s :=
        (analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul x)
      rw [scaled]
      exact analyticAt_const.mul (sqrt_analytic y (factor_pos p u (by omega)))
  exact (analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul h)

public theorem analytic (p : Hit a q) : AnalyticOnNhd ℝ (adjusted a q) (Ico 0 (coord a)) := by
  intro s u
  have h : AnalyticAt ℝ (product (word a q) q) s := by
    exact Finset.analyticAt_fun_prod _ fun _ b ↦ factor_analytic p u (Finset.mem_range.mp b)
  exact (analyticAt_const.sub (analyticAt_id.div_const)).div h (product_pos p u).ne'

end Radical

end
end MandelbrotArea.Rigidity.Segment
