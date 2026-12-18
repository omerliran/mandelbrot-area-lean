module

public import MandelbrotArea.RescaleGain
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
# Separation of dynamical radii and monotonicity of return times
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Window
variable (h : Window c n w v L R ε)
include h

public lemma expansion (a : Step L ε i (i+1+q)) (l : i+1+q < n)
    (d : Branch c n q B (‖(quad c)^[i] w‖^2)) (e : 3*ε ≤ slope L i) :
    ‖(quad c)^[i] w‖^2*‖dyn c q‖ ≤ 3*‖(quad c)^[i+1+q] w‖ := by
  have t := d.variation (x:=(quad c)^[i+1] w) (by
    rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow])
  have k : slope L (i+1+q) ≤ 3*slope L i := by
    linarith only [(abs_le.mp a.ratio).1,e]
  apply le_of_mul_le_mul_right _ (show 0 < slope L i by linarith only [h.error,e])
  linarith only [h.chain l,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (sq_nonneg ‖(quad c)^[i] w‖))
      (slope_nonneg L i),
    mul_le_mul_of_nonneg_left k (norm_nonneg ((quad c)^[i+1+q] w))]

/-- Consecutive significant phases have very different dynamical radii.
The larger the available annulus, the greater the separation. -/
public theorem grows (a : Step L ε i (i+1+q)) (l : i+1+q < n)
    (d : Branch c n q B (‖(quad c)^[i] w‖^2)) (e : 3*ε ≤ slope L i) (s : NoShort c n) :
    B*‖(quad c)^[i] w‖^2 < 144*‖(quad c)^[i+1+q] w‖^2 := by
  have v := h.expansion a l d e
  have u := pow_le_pow_left₀ (by positivity) v 2
  linarith only [u,mul_lt_mul_of_pos_right (d.gain s) d.positive]

/-- The true critical orbit has a particularly close return at the gap time. -/
public theorem return_bound (a : Step L ε i (i+1+q)) (l : i+1+q < n)
    (d : Branch c n q B (‖(quad c)^[i] w‖^2)) (e : 3*ε ≤ slope L i) :
    B*‖critical q c‖ ≤ 6*‖(quad c)^[i+1+q] w‖ := by
  linarith only [d.offset,h.expansion a l d e]

end Window

public theorem Branch.ordered (a : Branch c n q B d) (b : Branch c n m B r) (t : d ≤ r) :
    m ≤ q := by
  by_contra! g
  obtain ⟨y,e,s⟩ := a.zero
  have v : y ∈ ball c (B*r) := by
    apply mem_ball.mpr
    linarith only [s,t,b.positive,mul_le_mul_of_nonneg_right a.large
      (dist_nonneg (x:=y) (y:=c)),mul_le_mul_of_nonneg_right a.large b.positive.le]
  have k : deriv ((quad c)^[m]) y ≠ 0 := by
    exact b.univalent.deriv_ne_zero isOpen_ball v (iterate_entire c m _ (mem_univ _))
  apply k
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm,iterate_add]
  have u := ((iterate_entire c q y (mem_univ y)).differentiableAt.hasDerivAt)
  have t' := (quad_deriv c ((quad c)^[q] y)).comp y u
  rw [e,mul_zero,zero_mul] at t'
  have g' : HasDerivAt ((quad c)^[q+1]) 0 y := by
    rw [iterate_succ']
    exact t'
  rw [((iterate_entire c p _ (mem_univ _)).differentiableAt.hasDerivAt.comp y g').deriv,mul_zero]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
