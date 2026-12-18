module

public import MandelbrotArea.UnitPaths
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
# One real integral for the unweighted sum of the exponential samples
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory
variable {c : ℝ}

variable {F G H : ℝ → ℝ}

namespace Extension
variable (d : Extension F)

@[expose] public def route (y t : ℝ) :=
  weight t • d.kernel (pt (road d.start t) y)

@[expose] public def side (t : ℝ) :=
  (2:ℝ) • d.kernel (pt d.start (wall t))

@[expose] public def integrandC (t : ℝ) :=
  d.route (-1) t - d.route 1 t - I * d.side t

@[expose] public def integrand (t : ℝ) := (d.integrandC t).im / (2*π)

public theorem unit_complex (h : HasSum (fun n : ℕ ↦ Real.exp (F n)) a) :
    IntegrableOn d.integrandC (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, d.integrandC t) = (a:ℂ) * (2*π*I) := by
  have r (y : ℝ) (p : |y| = 1) :
      IntegrableOn (d.route y) (Ioo 0 1) ∧
      (∫ t in Ioo (0:ℝ) 1, d.route y t) = d.ray y :=
    road_change _ (d.horizontal_integrable p h.summable)
  obtain ⟨l,u⟩ := r (-1) (by norm_num)
  obtain ⟨m,v⟩ := r 1 (by norm_num)
  have q : IntegrableOn d.side (Ioo 0 1) ∧
      (∫ t in Ioo (0:ℝ) 1, d.side t) =
        (∫ y in (-1:ℝ)..1, d.kernel (pt d.start y)) :=
    wall_change (d.vertical_interval 0)
  have w := q.1.const_mul I
  refine ⟨(l.sub m).sub w,?_⟩
  unfold integrandC
  rw [integral_sub (f:=fun t ↦ d.route (-1) t - d.route 1 t) (l.sub m) w,integral_sub l m,u,v,integral_const_mul,q.2]
  exact d.contour h

public theorem unit (h : HasSum (fun n : ℕ ↦ Real.exp (F n)) a) :
    IntegrableOn d.integrand (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, d.integrand t) = a := by
  obtain ⟨q,e⟩ := d.unit_complex h
  refine ⟨(Complex.imCLM.integrable_comp q).div_const (2*π),?_⟩
  change (∫ t in Ioo (0:ℝ) 1, Complex.imCLM (d.integrandC t) / (2*π)) = a
  rw [integral_div,Complex.imCLM.integral_comp_comm q,e,Complex.imCLM_apply,← mul_assoc,
    Complex.mul_I_im]
  simp

end Extension

end
end MandelbrotArea.AnalyticSum
