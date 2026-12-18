module

public import MandelbrotArea.RescaleRim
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# An omitted half plane for each low slope after a large slope
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Window
variable (h : Window c n w v L R ε)
include h

/-- A common argument on a circle suffices, even when radial
variation from its center is very large in the logarithmic chart. -/
public theorem cap (l : i < n) (g : i+1+q < n) (b : 1 ≤ B)
    (e : 64*ε ≤ slope L i) (k : 2*(Real.log B + π) < R*slope L i)
    (a : slope L (i+1+q) ≤ ε) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ y ∈ closedBall c (B*sqsize c w i),
      ‖(quad c)^[q] y-u‖ ≤ ‖u‖/4 := by
  have ee : 2*ε ≤ slope L i := by linarith only [e,h.error]
  obtain ⟨x,p,d⟩ := h.lift (t:=(Real.log B:ℂ)/2) l ee (by
    rw [norm_div,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (Real.log_nonneg b)]
    linarith only [k,Real.pi_pos])
  let j := i+1+q
  let u := (quad c)^[j] (w+v*x)
  have nz : u ≠ 0 := by
    unfold u
    rw [h.repr j g _ p]
    exact mul_ne_zero (h.free j g) (Complex.exp_ne_zero _)
  have m : 0 < B*sqsize c w i := by
    have := zero_lt_one.trans_le b
    have := norm_pos_iff.mpr (h.free i l)
    unfold sqsize; positivity
  refine ⟨u,nz,?_⟩
  intro y y'
  let H := fun y ↦ (quad c)^[q] y-u
  have f : Differentiable ℂ H := fun z ↦
    (iterate_entire c q z (mem_univ z)).differentiableAt.sub_const _
  have Y : y ∈ closure (ball c (B*sqsize c w i)) := by rwa [closure_ball _ m.ne']
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball f.diffContOnCl ?_ Y
  rw [frontier_ball _ m.ne']
  intro t t'
  have r : ‖t-c‖ = B*‖(quad c)^[i] w‖^2 := by rw [← dist_eq_norm]; exact mem_sphere.mp t'
  obtain ⟨s,S,P,U⟩ := turn_log b (h.free i l) r
  obtain ⟨z,Z,lz⟩ := h.lift (t:=s) l ee (by linarith only [P,k])
  have F := h.short_arc l g p Z (by rw [lz,d];exact S) e a
  have y0 : (quad c)^[i+1] (w+v*z) = t := by
    rw [iterate_succ_apply',h.repr _ l _ Z,lz,quad,U,sub_add_cancel]
  have y1 : (quad c)^[q] t = u*Complex.exp (L j z-L j x) := by
    rw [← y0,← iterate_add_apply,Nat.add_comm q,h.repr _ g z Z]
    unfold u
    rw [h.repr _ g x p,mul_assoc,← Complex.exp_add,add_sub_cancel]
  have t0 := (Complex.norm_exp_sub_one_le (F.trans (by norm_num))).trans
    (show 2*‖L j z-L j x‖ ≤ 1/4 by linarith only [F])
  unfold H
  rw [y1,← mul_sub_one,norm_mul,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left t0 (norm_nonneg _)

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
