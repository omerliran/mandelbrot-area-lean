module

public import MandelbrotArea.OuterHalf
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The conformal radius after removing a half disk
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent.Cut
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


@[expose] public def arc (a : ℝ) (z : ℂ) := outer a (((1-a^2:ℝ):ℂ)*z)

public lemma scale_right (v : 0 < 1-a^2) (p : 0 < z.re) :
    0 < (((1-a^2:ℝ):ℂ)*z).re := by
  rw [Complex.re_ofReal_mul]
  exact mul_pos v p

public lemma arc_right (v : 0 < 1-a^2) (p : 0 < z.re) : 0 < (arc a z).re :=
  outer_right (scale_right v p) a

public lemma arc_ana (v : 0 < 1-a^2) (p : 0 < z.re) : AnalyticAt ℂ (arc a) z :=
  (outer_ana (scale_right v p) a).comp (f:=fun w ↦ (((1-a^2:ℝ):ℂ)*w))
    (analyticAt_const.mul analyticAt_id)

public lemma arc_inj (v : 0 < 1-a^2) (p : 0 < z.re) (t : 0 < w.re)
    (e : arc a z = arc a w) : z = w :=
  mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr v.ne')
    (outer_inj (scale_right v p) (scale_right v t) e)

public lemma equation (v : 0 < 1-a^2) (p : 0 < z.re) :
    arc a z - (a:ℂ)^2/arc a z = ((1-a^2:ℝ):ℂ)*z :=
  outer_eq (scale_right v p) a

public lemma arc_one (v : 0 < 1-a^2) : arc a 1 = 1 := by
  have t : 0 < (1:ℂ).re := by simp
  have b : arc a 1 ≠ 0 := outer_ne (scale_right v t) a
  have u := congrArg (fun z ↦ z * arc a 1) (equation v t)
  rw [sub_mul,div_mul_cancel₀ _ b] at u
  push_cast at u
  have f : (arc a 1-1)*(arc a 1+(a:ℂ)^2) = 0 := by linear_combination u
  rcases mul_eq_zero.mp f with p|p
  · exact sub_eq_zero.mp p
  have m := congrArg Complex.re p
  rw [Complex.add_re,← Complex.ofReal_pow,Complex.ofReal_re,Complex.zero_re] at m
  linarith [arc_right v t,sq_nonneg a]

public lemma arc_slope (v : 0 < 1-a^2) :
    HasDerivAt (arc a) (((1-a^2)/(1+a^2):ℝ):ℂ) 1 := by
  have t : 0 < (1:ℂ).re := by simp
  have d := (arc_ana v t).differentiableAt.hasDerivAt
  have e : arc a 1 ≠ 0 := by rw [arc_one v]; norm_num
  have b := d.fun_sub ((hasDerivAt_const _ ((a:ℂ)^2)).fun_div d e)
  have m : (fun z ↦ ((1-a^2:ℝ):ℂ)*z) =ᶠ[𝓝 (1:ℂ)]
      (fun z ↦ arc a z-(a:ℂ)^2/arc a z) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds t)]
      with z h using (equation v h).symm
  have h := (b.congr_of_eventuallyEq m).unique
    ((hasDerivAt_id' (1:ℂ)).const_mul ((1-a^2:ℝ):ℂ))
  rw [arc_one v] at h
  have y : (((1-a^2)/(1+a^2):ℝ):ℂ) = deriv (arc a) 1 := by
    rw [Complex.ofReal_div,div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity))]
    push_cast at h ⊢
    simp only [one_pow,div_one] at h
    linear_combination -h
  rw [y]
  exact d

end
end MandelbrotArea.Univalent.Cut
