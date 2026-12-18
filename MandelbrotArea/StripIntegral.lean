module

public import MandelbrotArea.EdgeBounds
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
# The integral identity for a half strip
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory
variable {c : ℝ}

public lemma telescope {V : ℕ → ℂ} (h : Summable V) :
    HasSum (fun n ↦ V (n+1)-V n) (-V 0) := by
  have a := ((hasSum_nat_add_iff' 1).mpr h.hasSum).sub h.hasSum
  rw [Finset.sum_range_one,sub_right_comm,sub_self,zero_sub] at a
  exact a

variable {F G H : ℝ → ℝ}

namespace Extension
variable (d : Extension F)

@[expose] public def start := cut d.scale.k 0

@[expose] public def ray (y : ℝ) :=
  ∫ x in Ioi d.start, d.kernel (pt x y)

public theorem contour (h : HasSum (fun n : ℕ ↦ Real.exp (F n)) a) :
    d.ray (-1) - d.ray 1 - vertical d.kernel d.start = (a:ℂ) * (2*π*I) := by
  have l := slices_sum (d.horizontal_integrable (by norm_num : |(-1:ℝ)| = 1) h.summable)
  have u := slices_sum (d.horizontal_integrable (by norm_num : |(1:ℝ)| = 1) h.summable)
  have v : Summable (fun n : ℕ ↦ vertical d.kernel (cut d.scale.k n)) :=
    Summable.of_norm_bounded (h.summable.mul_left (2*major)) (d.vertical_norm)
  have p := (l.sub u).add (telescope v)
  rw [sub_eq_add_neg (d.ray (-1)-d.ray 1)]
  apply p.unique
  apply ((Complex.hasSum_ofReal.mpr h).mul_right (2*π*I)).congr_fun
  intro n
  rw [← d.rect_kernel n,rect,add_sub_assoc]
  rfl

end Extension

end
end MandelbrotArea.AnalyticSum
