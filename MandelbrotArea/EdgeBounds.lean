module

public import MandelbrotArea.CellPartition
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
# Integration along the horizontal and vertical edges
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory
variable {c : ℝ}

public lemma high_edge (m : |t| = 1) (p : x ∈ Icc (cut k n) (cut k (n+1))) :
    Cell k n (pt x t) ∧ 1 ≤ ‖pt x t - (pole k n:ℂ)‖ := by
  refine ⟨mem_cell.mp ⟨by rwa [pt_re],by rw [pt_im,m]⟩,?_⟩
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,pt_im,Complex.ofReal_im,sub_zero,m]

public lemma left_edge (k n : ℕ) (p : |t| ≤ 1) :
    Cell k n (pt (cut k n) t) ∧ 1 ≤ ‖pt (cut k n) t - (pole k n:ℂ)‖ := by
  refine ⟨⟨by rw [pt_re],by rw [pt_re]; exact (cut_increasing _).monotone (Nat.le_succ _),
    by rwa [pt_im]⟩,?_⟩
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re,pt_re,Complex.ofReal_re]
  linarith [neg_le_abs (cut k n-pole k n),(pole_gaps k n).1]

public lemma separated (h : 1 ≤ ‖z-w‖) : z ≠ w := by
  rintro rfl
  norm_num at h

variable {F G H : ℝ → ℝ}

namespace Extension
variable (d : Extension F)

public lemma horizontal_diff (m : |t| = 1) (p : cut d.scale.k 0 ≤ x) :
    DifferentiableAt ℂ d.kernel (pt x t) := by
  obtain ⟨n,q⟩ := covered p
  obtain ⟨r,u⟩ := high_edge m q
  exact d.kernel_diff r (separated u)

public lemma vertical_diff (n : ℕ) (h : |t| ≤ 1) :
    DifferentiableAt ℂ d.kernel (pt (cut d.scale.k n) t) :=
  d.kernel_diff (left_edge _ _ h).1 (separated (left_edge _ _ h).2)

public lemma horizontal_interval (m : |t| = 1) (n : ℕ) :
    IntervalIntegrable (fun x ↦ d.kernel (pt x t)) volume
      (cut d.scale.k n) (cut d.scale.k (n+1)) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ((cut_increasing _).monotone (Nat.le_succ _))]
  intro x hx
  have p := ((cut_increasing _).monotone (Nat.zero_le _)).trans hx.1
  exact ((d.horizontal_diff m p).continuousAt.comp (f:=fun x ↦ pt x t) (pt_horiz t).continuousAt).continuousWithinAt

public lemma horizontal_integrable (m : |t| = 1) (h : Summable fun n : ℕ ↦ Real.exp (F n)) :
    IntegrableOn (fun x ↦ d.kernel (pt x t)) (Ioi (cut d.scale.k 0)) := by
  apply slices_integrable (fun n ↦ (d.horizontal_interval m n).1)
    ((h.mul_left major).mul_left π)
  intro n
  apply cauchy_area (c:=pole d.scale.k n) ((cut_increasing _).monotone (Nat.le_succ _))
    (mul_nonneg major_pos.le (Real.exp_pos _).le) (d.horizontal_interval m n)
  intro x v
  obtain ⟨q,a⟩ := high_edge m v
  simpa only [pt_re] using d.kernel_bound q a

public lemma vertical_interval (n : ℕ) :
    IntervalIntegrable (fun t ↦ d.kernel (pt (cut d.scale.k n) t)) volume (-1) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num)]
  intro x hx
  exact ((d.vertical_diff n (abs_le.mpr hx)).continuousAt.comp
    (pt_vert _).continuousAt).continuousWithinAt

public lemma vertical_norm (n : ℕ) :
    ‖vertical d.kernel (cut d.scale.k n)‖ ≤ 2*major*Real.exp (F n) := by
  rw [vertical,norm_mul,Complex.norm_I,one_mul]
  have h (x : ℝ) (m : x ∈ uIoc (-1:ℝ) 1) :
      ‖d.kernel (pt (cut d.scale.k n) x)‖ ≤ major*Real.exp (F n) := by
    rw [uIoc_of_le (by norm_num)] at m
    obtain ⟨q,l⟩ := left_edge d.scale.k n (abs_le.mpr (Ioc_subset_Icc_self m))
    exact d.coarse q l
  apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans
  norm_num
  exact le_of_eq (by ring)

end Extension

end
end MandelbrotArea.AnalyticSum
