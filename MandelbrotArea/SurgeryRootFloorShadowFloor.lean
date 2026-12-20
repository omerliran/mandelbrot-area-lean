module

public import MandelbrotArea.SurgeryRootFloorReciprocalLoss
public import MandelbrotArea.RescaleLocal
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# An exponential separation estimate for preimages of zero
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Renorm.Expansion Renorm.Julia Renorm.Contraction
variable {u v b t : ℝ} {h q l : ℕ}

public lemma small_step (a : x ∈ body c) (p : 0 ≤ t) (e : t ≤ 1)
    (g : dist z x ≤ t*(1+t)) :
    dist (quad c z) (quad c x) ≤ 4*t*(1+4*t) := by
  have v : ‖x‖ ≤ 2 := a 0
  have b : dist z x ≤ 2*t := by linarith only [g,mul_le_mul_of_nonneg_left e p]
  linarith only [step_distance c z x,
    mul_le_mul_of_nonneg_right v (dist_nonneg (x:=z) (y:=x)),g,
    pow_le_pow_left₀ dist_nonneg b 2,sq_nonneg t]

public theorem small_shadow (a : x ∈ body c) (g : dist z x ≤ t)
    (e : (4:ℝ)^h*t ≤ 1) :
    dist ((quad c)^[h] z) ((quad c)^[h] x) ≤ (4:ℝ)^h*t*(1+4^h*t) := by
  have p := dist_nonneg.trans g
  induction h with
  | zero =>
    simpa only [pow_zero,one_mul,iterate_zero_apply] using
      g.trans (le_mul_of_one_le_right p (le_add_of_nonneg_right p))
  | succ h ih =>
    have l : (4:ℝ)^h*t ≤ 1 := le_trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ h)) p) e
    have u : (quad c)^[h] x ∈ body c := by
      intro j
      rw [point,← iterate_add_apply]
      exact a _
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc _ _ t]
    exact small_step u (by positivity) l (ih l)

/-- Every preimage of positive depth stays at least a fixed
multiple of 4 to the negative depth from zero. -/
public theorem preimage_floor (s : c ∈ exceptional) (l : 0 < h)
    (e : (quad c)^[h] x = 0) :
    1 ≤ 3*(4:ℝ)^h*‖x‖ := by
  rcases h with _|q
  · omega
  have v : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    rw [iterate_succ_apply,show quad c 0 = c by simp [quad],← critical_eq] at e
    exact LocalSize.no_zero s.2 q e
  by_contra! b
  rw [pow_succ] at b
  have w : (4:ℝ)^q*(5*‖x‖^2) ≤ ‖x‖/2 := by
    linarith only [mul_lt_mul_of_pos_right b v,v]
  rw [iterate_succ_apply] at e
  have o : x ∈ body c := root_bounded s.1
    (show (quad c)^[q+1] x = 0 by rw [iterate_succ_apply];exact e)
  have f : (4:ℝ)^q*(5*‖x‖^2) ≤ 1 := by
    linarith only [w,show ‖x‖ ≤ 2 from o 0]
  apply s.2
  refine mem_iUnion.mpr ⟨q+1,disk_attracts (z:=0) v (by linarith only [v] : ‖x‖ < 2*‖x‖) ?_⟩
  intro y t
  have V : dist (quad c y) (quad c x) ≤ 5*‖x‖^2 := by
    rw [dist_eq_norm,quad,quad,add_sub_add_right_eq_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp t).le 2]
  have a := small_shadow (root_bounded s.1 e) V f
  rw [e] at a
  rw [mem_closedBall,iterate_succ_apply]
  exact a.trans ((mul_le_mul w (by linarith only [f] : 1+4^q*(5*‖x‖^2) ≤ 2)
    (by positivity) (by positivity)).trans_eq (by ring))

end
end MandelbrotArea.Periods.Surgery.RootFloor
