module

public import MandelbrotArea.SurgeryRootFloorAnnularStep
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
# An annulus free through the entire remaining orbit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
variable {q : ℕ} {K : ℝ}

/-- A root at comparable distance from the critical value would bound
the logarithmic derivative throughout the inner disk. The depth of
that root can use the full remaining time after j. -/
public theorem speed_gap (h : Clear c n r) (e : j+1+k = n)
    (X : dist x c ≤ r^2) (W : dist w c ≤ 2*r^2) (t : 1 ≤ K)
    (v : Punctures.cost 2 K + 1 < r^2 * speed c j w) :
    GapAt c k K (dist ((quad c)^[j+1] x) c) := by
  intro i l y Y
  rw [LastDisk.offset]
  by_contra! a
  have p := sq_pos_of_pos h.pos
  have b : y ≠ c := by
    rintro rfl
    exact h.strict (by omega : i < n) (by rw [dist_self];positivity) Y
  have G : Core c (8*r^2) (4*r^2) (4*r^2) 2 := ⟨by positivity,by linarith,by linarith⟩
  let M := Punctures.cost 2 K
  have m : 0 < M := one_pos.trans_le (cost_one t 2)
  have C (z) (Z : dist z c ≤ 4*r^2) :
      Relative K M (sqsize c x j) (dist y c) (sqsize c z j) (dist y c) :=
    carry_orbit (f:=fun _ ↦ c) (g:=id) (Y:=fun _ ↦ y) G
      (mem_closedBall.mpr (by linarith only [X,p])) (mem_closedBall.mpr Z)
      t analyticOnNhd_const analyticOnNhd_id analyticOnNhd_const
      (fun z m _ o ↦ h.strict o (by linarith only [mem_ball.mp m,p] : dist z c ≤ 1000*r^2))
      (fun _ _ ↦ b) (fun _ _ ↦ Y) (by omega : j+1+i < n)
  have A := (C w (by linarith only [W,p])).lower a.2
  let F := (quad c)^[j]
  have Q : MapsTo F (ball w (r^2)) (closedBall (F w) ((M+1)*‖F w‖)) := by
    intro z Z
    have T := (C z (by linarith only [mem_ball.mp Z,W,p,dist_triangle z w c])).upper a.1
    have D : ‖F z‖ ≤ M*‖F w‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq M,mul_assoc]
      exact T.trans (mul_le_mul_of_nonneg_left A m.le)
    exact mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans (by linarith only [D]))
  have U := Complex.norm_deriv_le_div_of_mapsTo_ball
    ((iterate_entire c j).differentiableOn.mono (subset_univ _)) Q p
  have S : 0 < ‖F w‖ := norm_pos_iff.mpr (h.strict (by omega : j < n)
    (by linarith only [W,p] : dist w c ≤ 1000*r^2))
  apply v.not_ge
  rw [speed,norm_div,← mul_div_assoc,div_le_iff₀ S,mul_comm (r^2)]
  exact (le_div_iff₀ p).mp U

end
end MandelbrotArea.Periods.Surgery.RootFloor
