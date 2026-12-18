module

public import MandelbrotArea.QuadTransferTangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Transfer with a terminal defect determined by the last return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

@[expose] public def background (c : ℂ) (n : ℕ) (b : ℕ → ℂ) :=
  differential n (fun i ↦ critical i c) b

@[expose] public def form (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (z : ℂ) :=
  2/z^2 + (b n - mass b n)/z + background c n b z

/-- The residual double pole at zero and its translated pole at u. -/
@[expose] public def defect (u t : ℂ) := u * (2*u-3*t) / (t^2 * (t-u)^2)

public lemma pair (c : ℂ) (p : x ≠ 0) (r : z ≠ 0) (t : quad c z ≠ quad c x) (v : ℂ) :
    pole x (2*x*v+1/x) z + pole x (2*x*v+1/x) (-z) =
      (2*z)^2 * (pole (quad c x) v (quad c z) - v/(quad c z-c)) := by
  have y : z^2-x^2 ≠ 0 := sub_ne_zero.mpr (fun e ↦ t (by rw [quad,quad,e]))
  have a : z-x ≠ 0 := sub_ne_zero.mpr fun e ↦ t (congrArg _ e)
  have d : -z-x ≠ 0 := sub_ne_zero.mpr fun e ↦ t (by rw [← e,quad,quad,neg_sq])
  unfold pole quad
  rw [add_sub_add_right_eq_sub,add_sub_cancel_right]
  field_simp
  ring

public lemma localized (p : u ≠ 0) (y : z ≠ 0) (h : z ≠ u) :
    2/z^2 + (1/u)/z - pole u (1/u) z = defect u z := by
  have t := sub_ne_zero.mpr h
  unfold pole defect
  field_simp
  ring

namespace Chain
variable (h : Chain c n b)
include h

public lemma shifted (r : z ≠ 0) (t : ∀ i < n, quad c z ≠ critical (i+1) c) :
    background c n b z + background c n b (-z) =
      (2*z)^2 * (background c n b (quad c z) + pole (critical n c) (b n) (quad c z)
        - 1/(quad c z-c)^2 - mass b n/(quad c z-c)) := by
  let F i := pole (critical i c) (b i) (quad c z)
  have e (i) (l : i ∈ Finset.range n) :
      pole (critical i c) (b i) z + pole (critical i c) (b i) (-z) =
      (2*z)^2 * (F (i+1) - b (i+1)/(quad c z-c)) := by
    have p := Finset.mem_range.mp l
    change pole (critical i c) (b i) z + pole (critical i c) (b i) (-z) =
      (2*z)^2 * (pole (quad c (critical i c)) (b (i+1)) (quad c z) - b (i+1)/(quad c z-c))
    rw [h.step i p]
    exact pair c (regular_point h.regular p.le) r (t i p) _
  have k := Finset.sum_range_sub F n
  rw [Finset.sum_sub_distrib,show F 0 = 1/(quad c z-c)^2 + b 0/(quad c z-c) by rfl] at k
  unfold background differential
  rw [← Finset.sum_add_distrib,Finset.sum_congr rfl e,← Finset.mul_sum,
    Finset.sum_sub_distrib,← Finset.sum_div,mass,Finset.sum_range_succ',add_div]
  congr 1
  change (∑ i ∈ Finset.range n, F (i+1)) - _ =
    (∑ i ∈ Finset.range n, F i) + F n - _ - _
  linear_combination k

public theorem transport (r : z ≠ 0) (s : quad c z ≠ 0) (v : quad c z ≠ critical n c)
    (t : ∀ i < n, quad c z ≠ critical (i+1) c) :
    form c n b z + form c n b (-z) =
    (2*z)^2 * (form c n b (quad c z) - defect (critical n c) (quad c z) -
      mass b n * (1/(quad c z-c) - 1/quad c z)) := by
  have g := h.shifted r t
  have o := localized (regular_point h.regular le_rfl) s v
  rw [← h.last] at o
  have a : (2*z)^2 * (1/(quad c z-c)^2) = 2/z^2 + 2/(-z)^2 := by
    rw [quad,add_sub_cancel_right,neg_sq]
    field_simp
    ring
  unfold form
  rw [div_neg,sub_div,sub_div]
  linear_combination g - a - (2*z)^2 * o

end Chain

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
