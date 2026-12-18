module

public import MandelbrotArea.RescaleRise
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
# Locating the terminal value by comparing two derivative times
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace TwoMinima
variable (h : TwoMinima c n K i j l)
include h

public lemma coupled :
    ‖critical j c‖^2 * ‖dyn c (i+1)‖ ≤ 3*‖critical i c‖^2 * ‖dyn c (j+1)‖ := by
  have v := h.step.lt
  have t := h.step.scale.relative rfl (show i+1+gap i j = j by unfold gap; omega)
  rwa [sqsize,← critical_eq] at t

/-- If the final derivative is too small for an inverse of radius r,
a critical value with index in the short initial segment is forced. -/
public theorem shadow (s : c ∉ attracting) (a : 0 < r)
    (t : 6*‖critical i c‖*‖dyn c n‖ < r*‖dyn c i‖) :
    ∃ m ≤ l, dist (critical m c) (critical n c) < r := by
  have z : (quad c)^[l] (critical (j+1) c) = critical n c := by
    rw [critical_eq,← iterate_add_apply,Nat.add_comm,h.index,← critical_eq]
  have d : dist (critical (j+1) c) c = ‖critical j c‖^2 := by
    rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,
      norm_pow,← critical_eq]
  have e : ‖dyn c n‖ =
      ‖deriv ((quad c)^[l]) (critical (j+1) c)‖ * ‖dyn c (j+1)‖ := by
    rw [← norm_mul,← dyn_add,Nat.add_comm,h.index]
  have x := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have w := h.coupled
  rw [critical_step c i] at w
  rw [e] at t
  apply terminal_near a z
  rw [d]
  apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c i))
  apply lt_of_mul_lt_mul_right _ x.le
  linarith only [mul_lt_mul_of_pos_left t x, mul_le_mul_of_nonneg_right w
    (norm_nonneg (deriv ((quad c)^[l]) (critical (j+1) c)))]

end TwoMinima

namespace TwoMinima
variable (h : TwoMinima c n K i j l)
include h

public theorem closest (s : c ∉ attracting) (k : 1 ≤ K) :
    ∃ m ≤ l, 32*(K*‖critical i c‖) ≤ ‖critical m c‖ ∧
      dist (critical m c) (critical n c)*‖dyn c i‖ ≤ 6*‖critical i c‖*‖dyn c n‖ := by
  obtain ⟨m,a,b⟩ := Finset.exists_min_image (Finset.range (l+1))
    (fun m ↦ dist (critical m c) (critical n c))
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have w := Nat.lt_succ_iff.mp (Finset.mem_range.mp a)
  refine ⟨m,w,(h.step.cleared (K:=K) le_rfl).before s k (w.trans_lt h.shorter),?_⟩
  by_contra! d
  have e := pos_of_mul_pos_left
    ((by positivity : 0 ≤ 6*‖critical i c‖*‖dyn c n‖).trans_lt d) (norm_nonneg _)
  obtain ⟨m',w',y⟩ := h.shadow s e d
  exact y.not_ge (b m' (Finset.mem_range.mpr (Nat.lt_succ_of_le w')))

/-- A terminal value on the scale of the first minimum forces large
growth in the derivative up to time n. -/
public theorem large (s : c ∉ attracting) (k : 1 ≤ K)
    (t : ‖critical n c‖ ≤ 26*K*‖critical i c‖) :
    K*‖dyn c i‖ ≤ ‖dyn c n‖ := by
  obtain ⟨m,_,u,v⟩ := h.closest s k
  have d := dist_triangle (critical m c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at d
  have p := norm_pos_iff.mpr (LocalSize.no_zero s i)
  apply le_of_mul_le_mul_left _ p
  have a : 6*K*‖critical i c‖ ≤ dist (critical m c) (critical n c) := by
    linarith only [d,t,u]
  linarith only [v,mul_le_mul_of_nonneg_right a (norm_nonneg (dyn c i))]

public theorem collision (s : c ∉ attracting) (k : 1 ≤ K) (v : Low c A n) :
    ∃ m ≤ l, 32*K*dist (critical m c) (critical n c) ≤ 6*A*‖critical m c‖ := by
  obtain ⟨m,b,d,e⟩ := h.closest s k
  have j := h.step.lt.trans h.step.stop
  have u : NoShort c i := fun _ _ g ↦ s (mem_iUnion.mpr ⟨_,g⟩)
  have g := norm_pos_iff.mpr u.nonzero
  have p : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (v i j.le)) g
  have z : dist (critical m c) (critical n c) ≤ 6*A*‖critical i c‖ := by
    apply le_of_mul_le_mul_right _ g
    linarith only [e,mul_le_mul_of_nonneg_left (v i j.le) (norm_nonneg (critical i c))]
  refine ⟨m,b,?_⟩
  linarith only [mul_le_mul_of_nonneg_left z (zero_le_one.trans k),
    mul_le_mul_of_nonneg_left d p]

end TwoMinima

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
