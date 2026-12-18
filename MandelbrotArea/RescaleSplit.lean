module

public import MandelbrotArea.RescaleShadow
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
# Two alternatives at derivative records
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts

namespace TwoMinima
variable (h : TwoMinima c n K i j l)
include h

public lemma third : 3*(l+1) < n+1 := by
  have y := h.prior
  have z := h.shorter
  have t := h.index
  unfold gap at y z
  omega

public theorem weighted (s : c ∉ attracting) (k : 1 ≤ K) (v : Low c A (n+1)) :
    ∃ m ≤ l, 32*(K*‖critical i c‖) ≤ ‖critical m c‖ ∧
      dist (critical m c) (critical n c) * ‖critical n c‖ ≤ 6*A * ‖critical i c‖^2 := by
  obtain ⟨m,b,d,e⟩ := h.closest s k
  have j := h.step.lt.trans h.step.stop
  have u : NoShort c i := fun _ _ g ↦ s (mem_iUnion.mpr ⟨_,g⟩)
  have g := norm_pos_iff.mpr u.nonzero
  have a := v (i+1) (by omega)
  rw [critical_step,critical_step] at a
  refine ⟨m,b,d,le_of_mul_le_mul_right ?_ g⟩
  linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg (critical i c)),
    mul_le_mul_of_nonneg_right e (norm_nonneg (critical n c))]

public theorem split (s : c ∉ attracting) (k : 1 ≤ K) (v : Low c A (n+1)) :
    K*‖critical n c‖ ≤ A*‖critical i c‖ ∨
      ∃ m ≤ l, 16*K*‖critical i c‖ ≤ ‖critical n c‖ ∧
        K * dist (critical m c) (critical n c) ≤ A*‖critical i c‖ := by
  obtain ⟨m,b,d,e⟩ := h.weighted s k v
  have p := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have g := dist_triangle (critical m c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at g
  by_cases t : 16*K*‖critical i c‖ ≤ ‖critical n c‖
  · right
    refine ⟨m,b,t,le_of_mul_le_mul_right ?_ p⟩
    linarith only [e,mul_le_mul_of_nonneg_right t
      (dist_nonneg (x:=critical m c) (y:=critical n c)),mul_nonneg
      (mul_nonneg (zero_le_one.trans k) (dist_nonneg (x:=critical m c) (y:=critical n c))) p.le]
  left
  have y : 6*K*‖critical i c‖ ≤ dist (critical m c) (critical n c) := by
    linarith only [t,g,d,mul_pos (one_pos.trans_le k) p]
  apply le_of_mul_le_mul_right _ p
  linarith only [e,mul_le_mul_of_nonneg_right y (norm_nonneg (critical n c))]

end TwoMinima

/-- The derivative is measured at the same index as the gain here.
A bound at the next index suffices with the weaker conclusion in
`TwoMinima.split`. -/
public theorem early_collision (s : c ∈ exceptional) (d : ¬Ample c)
    (a : 0 < A) (p : 0 < δ) (k : 1 ≤ K) :
    ∀ᶠ n in atTop, Low c A n → δ ≤ gain c n →
      ∃ m, 3*(m+1) < n+1 ∧ K*dist (critical m c) (critical n c) ≤ A*‖critical m c‖ := by
  filter_upwards [two_minima s d (by positivity : 0 < 4*A) p k] with n t
  intro x y
  have v : ‖dyn c (n+1)‖ ≤ 4*A := by
    rw [critical_step]
    linarith only [x.bounded, mul_le_mul_of_nonneg_right (critical_bound s.1 n)
      (norm_nonneg (dyn c n))]
  obtain ⟨i,j,l,h⟩ := t v y
  obtain ⟨m,b,e⟩ := h.collision s.2 k x
  refine ⟨m,by have := h.third; omega,?_⟩
  linarith only [e,mul_nonneg a.le (norm_nonneg (critical m c))]

public theorem separated_coverage (s : c ∈ exceptional)
    (a : 0 < A) (p : 0 < δ) (o : 0 < ε)
    (f : ∃ᶠ n in atTop, Low c A n ∧ δ ≤ gain c n ∧
      ∀ m, 3*(m+1) < n+1 → ε*‖critical m c‖ ≤ dist (critical m c) (critical n c)) :
    Ample c := by
  by_contra d
  obtain ⟨K,k,r⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_gt_atTop (A/ε))).exists
  obtain ⟨n,⟨v,b,g⟩,t⟩ := (f.and_eventually (early_collision s d a p k)).exists
  obtain ⟨m,j,e⟩ := t v b
  have l := norm_pos_iff.mpr (LocalSize.no_zero s.2 m)
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ o).mp r) l,e,
    mul_le_mul_of_nonneg_left (g m j) (zero_le_one.trans k)]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
