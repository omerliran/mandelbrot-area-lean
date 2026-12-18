module

public import MandelbrotArea.CubicHarnack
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.Poisson

/-!
# Analytic weighting of a boundary estimate

The real part is the Poisson kernel times the boundary real part.
Cancel the pole in the disk and add a reflected term to preserve
the required real part on the circle.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Cartan
noncomputable section


variable {z w a : ℂ} {r R d t B x M P : ℝ} {f g h F G H : ℂ → ℂ}

@[expose] public def weight (z : ℂ) (r : ℝ) (f : ℂ → ℂ) (w : ℂ) :=
  f z + w * dslope f z w + conj z*w/((r:ℂ)^2-conj z*w) * (f w+conj (f z))

public lemma weight_zero (z : ℂ) (r : ℝ) (f : ℂ → ℂ) : weight z r f 0 = f z := by
  simp [weight]

public lemma weight_analytic (v : ‖z‖ < r) (u : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    AnalyticOnNhd ℂ (weight z r f) (closedBall 0 r) := by
  intro w m
  have p := (norm_nonneg z).trans_lt v
  have n : (r:ℂ)^2-conj z*w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have t := congrArg norm e
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le,norm_mul,RCLike.norm_conj] at t
    linarith only [t,mul_lt_mul_of_pos_right v p,
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp m) (norm_nonneg z)]
  have j : AnalyticAt ℂ (fun t ↦ conj z*t) w := analyticAt_const.mul analyticAt_id
  exact (analyticAt_const.add (analyticAt_id.mul (u _ m).dslope)).add
    ((j.div (analyticAt_const.sub j) n).mul ((u _ m).add analyticAt_const))

public lemma reflect (v : ‖z‖ < r) (s : w ∈ sphere (0:ℂ) r) :
    conj z*w/((r:ℂ)^2-conj z*w) = conj (z/(w-z)) := by
  have m := mem_sphere_zero_iff_norm.mp s
  have p : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg z).trans_lt (v.trans_eq m.symm))
  have y := Complex.conj_mul' w
  rw [m] at y
  rw [← y,← sub_mul, mul_div_mul_right _ _ p,map_div₀,map_sub]

public lemma weight_re (v : ‖z‖ < r) (s : w ∈ sphere (0:ℂ) r) (f : ℂ → ℂ) :
    (weight z r f w).re = ((w+z)/(w-z)).re * (f w).re := by
  have m : w ≠ z := fun e ↦ v.ne ((congrArg norm e.symm).trans (mem_sphere_zero_iff_norm.mp s))
  have j : f z+w*dslope f z w = f w+z/(w-z)*(f w-f z) := by
    rw [dslope_of_ne _ m,slope_def_field]
    field_simp [sub_ne_zero.mpr m]
    ring
  have y : (w+z)/(w-z) = 1+2*(z/(w-z)) := by
    field_simp [sub_ne_zero.mpr m]
    ring
  rw [weight,j,reflect v s,y,two_mul]
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.add_im,Complex.sub_im,Complex.one_re]
  ring

end
end MandelbrotArea.Cartan
