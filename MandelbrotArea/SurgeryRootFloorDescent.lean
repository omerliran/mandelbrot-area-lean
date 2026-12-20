module

public import MandelbrotArea.SurgeryRootFloorBound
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
# A quantitative inverse step from a lower bound on the derivative
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

/-- Moving a short distance down the segment towards the target is
strictly cheaper than paying for the entire displacement at rate A. -/
public lemma descend (h : 1 < A*‖deriv ((quad c)^[n]) x‖)
    (e : (quad c)^[n] x ≠ y) (v : x ∈ ball z R) :
    ∃ w ∈ ball z R, dist w z + A*dist ((quad c)^[n] w) y <
      dist x z + A*dist ((quad c)^[n] x) y := by
  let F := (quad c)^[n]
  have f : AnalyticAt ℂ F x := iterate_entire c n x (mem_univ _)
  have g : deriv F x ≠ 0 := by
    intro t
    change 1 < A*‖deriv F x‖ at h
    simp only [t,norm_zero,mul_zero] at h
    exact (not_lt_of_ge zero_le_one) h
  have G : ∃ u : ℂ → ℂ, ContinuousAt u (F x) ∧ u (F x) = x ∧
      ∀ᶠ b in 𝓝 (F x), F (u b) = b :=
    ⟨_,(f.analyticAt_localInverse g).continuousAt,
      (f.hasStrictDerivAt.eventually_left_inverse g).self_of_nhds,
      f.hasStrictDerivAt.eventually_right_inverse g⟩
  obtain ⟨u,a,q,t⟩ := G
  have a₁ := a.tendsto
  rw [q] at a₁
  have r : Tendsto (fun b ↦ (c,u b,x)) (𝓝 (F x)) (𝓝 (c,x,x)) :=
    tendsto_const_nhds.prodMk_nhds (a₁.prodMk_nhds tendsto_const_nhds)
  have b : 1 < A*‖secant c x x n‖ := by
    rwa [secant_diag,← (state c x n).2.deriv]
  have l := (tendsto_const_nhds (x:=A) |>.mul
    (((continuous_secant n).norm.tendsto _).comp r)).eventually_const_lt b
  obtain ⟨s,S,m⟩ := Metric.mem_nhds_iff.mp
    (t.and (l.and (a₁.eventually (isOpen_ball.eventually_mem v))))
  have D : 0 < dist (F x) y := dist_pos.mpr e
  let j := min (s/2) (dist (F x) y)
  have j₀ : 0 < j := lt_min (half_pos S) D
  have j₁ : j ≤ dist (F x) y := min_le_right _ _
  have o := div_le_one D |>.mpr j₁
  obtain ⟨w,X,Y⟩ := exists_dist_eq (F x) y (sub_nonneg.mpr o)
    (div_pos j₀ D).le (sub_add_cancel _ _)
  rw [div_mul_cancel₀ _ D.ne',dist_comm] at X
  rw [sub_mul,div_mul_cancel₀ _ D.ne',one_mul] at Y
  obtain ⟨I,J,K⟩ := m (mem_ball.mpr (X.trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self S))))
  change F (u w) = w at I
  change 1 < A*‖secant c (u w) x n‖ at J
  have Z : u w ≠ x := by
    intro Q
    rw [Q] at I
    rw [← I,dist_self] at X
    exact j₀.ne X
  have E := distance_eq c (u w) x n
  change dist (F (u w)) (F x) = _ at E
  rw [I,X] at E
  refine ⟨u w,K,?_⟩
  change dist (u w) z + A*dist (F (u w)) y < dist x z + A*dist (F x) y
  rw [I,Y]
  linarith only [dist_triangle (u w) x z,mul_lt_mul_of_pos_right J (dist_pos.mpr Z),
    congrArg (A * ·) E]

/-- The estimate is made from an arbitrary point in a disk with a
uniform derivative floor. No injectivity on the disk is required. -/
public theorem advance (p : 0 < A)
    (h : ∀ u ∈ ball z R, 1 < A*‖deriv ((quad c)^[n]) u‖)
    (v : dist x z + A*dist ((quad c)^[n] x) y < R) :
    ∃ w, (quad c)^[n] w = y ∧
      dist w z ≤ dist x z + A*dist ((quad c)^[n] x) y := by
  let F := (quad c)^[n]
  have f : Continuous F := continuous_iff_continuousAt.mpr fun b ↦
    (iterate_entire c n b (mem_univ _)).continuousAt
  have X : dist x z < R :=
    (le_add_of_nonneg_right (mul_nonneg p.le dist_nonneg)).trans_lt v
  obtain ⟨w,_,m⟩ := (isCompact_closedBall z R).exists_isMinOn
    ⟨x,mem_closedBall.mpr X.le⟩ (f := fun u ↦ dist u z + A*dist (F u) y)
    ((continuous_id.dist continuous_const).add
      (continuous_const.mul (f.dist continuous_const))).continuousOn
  have M : dist w z ≤ dist x z + A*dist (F x) y :=
    (le_add_of_nonneg_right (mul_nonneg p.le dist_nonneg :
      0 ≤ A*dist (F w) y)).trans (m (mem_closedBall.mpr X.le))
  refine ⟨w,?_,M⟩
  by_contra Q
  have W := mem_ball.mpr (M.trans_lt v)
  obtain ⟨u,l,t⟩ := descend (h w W) Q W
  exact t.not_ge (m (ball_subset_closedBall l))

end
end MandelbrotArea.Periods.Surgery.RootFloor
