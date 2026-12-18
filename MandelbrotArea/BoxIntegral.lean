module

public import MandelbrotArea.ContourWeight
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Rectangle integral of a simple pole
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory
variable {c : ℝ}

@[expose] public def pt (x y : ℝ) : ℂ := x + y*I

@[simp] public lemma pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] public lemma pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]

public lemma pt_horiz (y : ℝ) : Continuous (fun x ↦ pt x y) :=
  Complex.continuous_ofReal.add continuous_const

public lemma pt_vert (x : ℝ) : Continuous (pt x) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

public lemma line_real (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y:ℂ)) 1 x := by
  simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp

@[expose] public def across (f : ℂ → ℂ) (a b y : ℝ) :=
  ∫ x in a..b, f (pt x y)

@[expose] public def vertical (f : ℂ → ℂ) (x : ℝ) :=
  I * ∫ y in (-1:ℝ)..1, f (pt x y)

@[expose] public def rect (f : ℂ → ℂ) (a b : ℝ) :=
  across f a b (-1) - across f a b 1 + vertical f b - vertical f a

@[expose] public def simple (c : ℝ) (z : ℂ) := 1/(z-c)

public lemma across_simple (h : t ≠ 0) :
    across (simple c) a b t =
      Complex.log (pt b t-c) - Complex.log (pt a t-c) := by
  have s (x : ℝ) : pt x t - c ∈ Complex.slitPlane := .inr (by simp [h])
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact (((line_real x).add_const ((t:ℂ)*I)).sub_const (c:ℂ)).clog_real (s x)
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div ((pt_horiz _).sub continuous_const).continuousOn
    (fun x _ ↦ Complex.slitPlane_ne_zero (s x))

public lemma vertical_simple (h : c < b) :
    vertical (simple c) b =
      Complex.log (pt b 1-c) - Complex.log (pt b (-1)-c) := by
  have s (y : ℝ) : pt b y - c ∈ Complex.slitPlane := .inl (by simp [sub_pos.mpr h])
  have q (y : ℝ) : HasDerivAt (fun y ↦ pt b y-c) I y := by
    simpa only [one_mul,pt] using
      (((line_real y).mul_const I).const_add (b:ℂ)).sub_const (c:ℂ)
  rw [vertical,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y ↦ Complex.log (pt b y-c))
  · intro y _
    rw [simple,← mul_div_assoc,mul_one]
    exact (q y).clog_real (s y)
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.mul (continuousOn_const.div
    ((pt_vert _).sub continuous_const).continuousOn
    (fun y _ ↦ Complex.slitPlane_ne_zero (s y)))

public lemma vertical_simple_left (h : a < c) :
    vertical (simple c) a =
      Complex.log (-(pt a 1-c)) - Complex.log (-(pt a (-1)-c)) := by
  have s (y : ℝ) : -(pt a y - c) ∈ Complex.slitPlane := .inl (by simpa using sub_neg.mpr h)
  have q (y : ℝ) : HasDerivAt (fun y ↦ -(pt a y-c)) (-I) y := by
    have p : HasDerivAt (fun y ↦ pt a y-c) I y := by
      simpa only [one_mul,pt] using
        (((line_real y).mul_const I).const_add (a:ℂ)).sub_const (c:ℂ)
    exact p.neg
  rw [vertical,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y ↦ Complex.log (-(pt a y-c)))
  · intro y _
    rw [simple,← mul_div_assoc,mul_one]
    simpa only [neg_div_neg_eq] using (q y).clog_real (s y)
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.mul (continuousOn_const.div
    ((pt_vert _).sub continuous_const).continuousOn
    (fun y _ ↦ neg_ne_zero.mp (Complex.slitPlane_ne_zero (s y))))

public lemma log_up (h : 0 < z.im) :
    Complex.log (-z) = Complex.log z - π*I := by
  apply Complex.ext
  · simp [Complex.log_re]
  simp [Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]

public lemma log_down (h : z.im < 0) :
    Complex.log (-z) = Complex.log z + π*I := by
  apply Complex.ext
  · simp [Complex.log_re]
  simp [Complex.log_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg h]

public lemma rect_simple (h : a < c) (j : c < b) :
    rect (simple c) a b = 2 * π * I := by
  rw [rect,across_simple (by norm_num : (-1:ℝ) ≠ 0),across_simple one_ne_zero,
    vertical_simple j,vertical_simple_left h,log_up (by simp),log_down (by simp)]
  ring

end
end MandelbrotArea.AnalyticSum
