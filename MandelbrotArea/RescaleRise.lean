module

public import MandelbrotArea.RescaleSuffix
public import MandelbrotArea.CubicRecord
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
# Relative derivative growth and a nearby postcritical point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Branch
variable (h : Branch c n q B d)
include h

public lemma moves (t : dist x c = d) :
    ‖(quad c)^[q] x‖ ≤ 6*d*‖deriv ((quad c)^[q]) x‖ := by
  have r := h.positive
  have l : 8*dist x c < B*d := by
    linarith only [t,r,mul_le_mul_of_nonneg_right h.large r.le]
  have v := (physical_growth ((iterate_entire c q).mono (subset_univ _)) h.univalent l).1
  rw [t,← critical_eq,(state c c q).2.deriv] at v
  change _ ≤ 2*d*‖dyn c q‖ at v
  have z := dist_triangle ((quad c)^[q] x) (critical q c) 0
  rw [dist_zero_right,dist_zero_right] at z
  linarith only [z,v,h.offset,mul_le_mul_of_nonneg_right h.large (norm_nonneg (critical q c)),
    mul_le_mul_of_nonneg_left (h.variation t) r.le,norm_nonneg (critical q c)]

/-- The derivative divided by the squared critical orbit size falls
by at most a constant factor across the transition. -/
public theorem relative (a : d = sqsize c c i) (g : i+1+q = j) :
    ‖critical j c‖^2 * ‖dyn c (i+1)‖ ≤ 3*d * ‖dyn c (j+1)‖ := by
  have e : j = q + (i+1) := by omega
  have t := h.moves (x:=critical (i+1) c) (by
    rw [a,critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,sqsize])
  rw [critical_eq,← iterate_add_apply,← e,← critical_eq,← critical_eq] at t
  rw [critical_step c j,show dyn c j = deriv ((quad c)^[q]) (critical (i+1) c) *
    dyn c (i+1) by rw [e,dyn_add],norm_mul]
  linarith only [mul_le_mul_of_nonneg_right t
    (mul_nonneg (norm_nonneg (critical j c)) (norm_nonneg (dyn c (i+1))))]

end Branch

/-- At least one point of the postcritical orbit, up to and including
time l, lies close to the terminal image on its derivative scale. -/
public lemma terminal_near (p : 0 < r) (e : (quad c)^[l] x = z)
    (t : 4*dist x c*‖deriv ((quad c)^[l]) x‖ < r) :
    ∃ m ≤ l, dist (critical m c) z < r := by
  by_contra! a
  obtain ⟨g,u,v⟩ := land p e (fun i h ↦ a i h.le)
  have b : ‖deriv g 0‖ ≤ 4*dist x c := by
    by_contra! k
    have w : c ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [mem_ball,v,dist_comm]
      linarith only [k]
    obtain ⟨y,m,h⟩ := koebe_quarter u.ana u.inj w
    have f := u.solves y m
    rw [h,← critical_eq] at f
    have d := a l le_rfl
    rw [f,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg p.le] at d
    exact d.not_gt (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp m))
  have y := u.slope Charts.center_mem
  rw [v] at y
  rw [(state c x l).2.deriv] at t
  change 4*dist x c*‖mulAt c x l‖ < r at t
  linarith only [y,t,mul_le_mul_of_nonneg_right b (norm_nonneg (mulAt c x l))]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
