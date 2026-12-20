module

public import MandelbrotArea.SurgeryRootFloorBoundedDrops
public import MandelbrotArea.CriticalCloseness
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
# A short root supplied by a second visit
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

/-- If the initial orbit avoids the triple disk, a point ending in
the small disk forces an actual root on the same branch. The bound
on the starting displacement is independent of the number of steps. -/
public theorem lift_visit (p : 0 < r) (s : ‖(quad c)^[m] x‖ ≤ r)
    (h : ∀ j ≤ m, 3*r ≤ ‖critical j c‖) :
    (∃ z, (quad c)^[m] z = 0 ∧ dist z c ≤ 9*dist x c) ∧
    r ≤ 2*dist x c*‖mulAt c x m‖ := by
  let y := (quad c)^[m] x
  have a : 0 < 2*r := by positivity
  have v (i) (l : i ≤ m) : 2*r ≤ dist (critical i c) y := by
    rw [dist_eq_norm]
    linarith only [h i l,norm_le_norm_sub_add (critical i c) y,show ‖y‖ ≤ r from s]
  obtain ⟨g,u,b⟩ := land a (show (quad c)^[m] x = y from rfl) (fun i t ↦ v i t.le)
  have d : ‖deriv g 0‖ ≤ 4*dist x c := by
    by_contra! e
    have j : c ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [b,mem_ball,dist_comm]
      linarith only [e]
    obtain ⟨w,t,k⟩ := koebe_quarter u.ana u.inj j
    have E := v m le_rfl
    have U := u.solves w t
    rw [k] at U
    rw [critical_eq,U,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg a.le] at E
    exact E.not_gt (mul_lt_of_lt_one_right a (mem_ball_zero_iff.mp t))
  have D := u.slope Charts.center_mem
  rw [b] at D
  refine ⟨?_,by linarith only [D,mul_le_mul_of_nonneg_left d (norm_nonneg (mulAt c x m))]⟩
  let w := -y/(↑(2*r):ℂ)
  have j : ‖w‖ ≤ 1/2 := by
    rw [show w = -y/(↑(2*r):ℂ) from rfl,norm_div,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg a.le,div_le_iff₀ a]
    linarith only [show ‖y‖ ≤ r from s]
  have l : ‖w‖ < 1 := by linarith only [j]
  refine ⟨g w,?_,(dist_triangle _ x _).trans ?_⟩
  · rw [u.solves w (mem_ball_zero_iff.mpr l)]
    have e : (↑(2*r):ℂ) ≠ 0 := by exact_mod_cast a.ne'
    rw [show w = -y/(↑(2*r):ℂ) from rfl,mul_div_cancel₀ _ e,add_neg_cancel]
  have t : dist (g w) x ≤ 8*dist x c := by
    rw [dist_eq_norm,← b]
    apply (Univalent.growth u.ana u.inj l).trans
    rw [b,div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr l))]
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith only [j] : 1/2 ≤ 1-‖w‖) 2
    linarith only [mul_le_mul d j (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left q (dist_nonneg (x:=x) (y:=c))]
  linarith only [t]

end
end MandelbrotArea.Periods.Surgery.RootFloor
