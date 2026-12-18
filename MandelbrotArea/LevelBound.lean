module

public import MandelbrotArea.BoundarySlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


/-!
# The zero level controls the whole analytic function

Bound the derivative only at the points where the real part vanishes.
A nearest such point and the boundary slope estimate control the real
part on a smaller disk. One more application of Borel–Carathéodory
bounds the full increment.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

@[expose] public def level (h : ℂ → ℂ) (a : ℂ) (r : ℝ) :=
  {z | z ∈ closedBall a r ∧ (h z).re = 0}

public lemma compact_level (u : AnalyticOnNhd ℂ h (closedBall a r)) :
    IsCompact (level h a r) := by
  have : CompactSpace (closedBall a r) := isCompact_iff_compactSpace.mp
    (isCompact_closedBall _ _)
  let f := fun v : closedBall a r ↦ (h v).re
  have t : Continuous f := Complex.continuous_re.comp
    (continuousOn_iff_continuous_domRestrict.mp u.continuousOn)
  have w := (isClosed_eq t (continuous_const (y := (0:ℝ)))).isCompact.image continuous_subtype_val
  convert w using 1
  ext v
  exact ⟨fun l ↦ ⟨⟨v,l.1⟩,l.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.2,hx⟩⟩

public theorem real_bound (u : AnalyticOnNhd ℂ h (closedBall a (2*r))) (p : 0 < r)
    (e : (h a).re = 0) (o : 0 ≤ B)
    (l : ∀ v ∈ level h a (2*r), ‖deriv h v‖ ≤ B) (t : y ∈ ball a r) :
    (h y).re ≤ 2*r*B := by
  by_cases g : (h y).re ≤ 0
  · exact g.trans (by positivity)
  have y₀ : 0 < (h y).re := lt_of_not_ge g
  have s : a ∈ level h a (2*r) := ⟨mem_closedBall_self (by positivity),e⟩
  obtain ⟨z,hz,m⟩ := (compact_level u).exists_isMinOn ⟨a,s⟩
    (continuous_const.dist continuous_id).continuousOn (f := fun z ↦ dist y z)
  have j : dist y z ≤ r := (m s).trans (mem_ball.mp t).le
  have k : 0 < dist y z := dist_pos.mpr (fun b ↦ y₀.ne (by rw [b,hz.2]))
  have b : ball y (dist y z) ⊆ closedBall a (2*r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by linarith [mem_ball.mp t]))
  have d : ∀ v ∈ ball y (dist y z), (h v).re ≠ 0 := by
    intro v hv eq
    have x : dist y z ≤ dist y v := m (show v ∈ level h a (2*r) from ⟨b hv,eq⟩)
    exact x.not_gt (by rw [dist_comm]; exact mem_ball.mp hv)
  exact (boundary (u.mono b) k y₀ d hz.2 rfl (u _ hz.1)).trans
    (mul_le_mul (by linarith) (l z hz) (norm_nonneg _) (by positivity))

public theorem increment (u : AnalyticOnNhd ℂ h (closedBall a (2*r))) (p : 0 < r)
    (e : (h a).re = 0) (o : 0 < B)
    (l : ∀ v ∈ level h a (2*r), ‖deriv h v‖ ≤ B) (t : y ∈ closedBall a (r/2)) :
    ‖h y - h a‖ ≤ 8*B*dist a y := by
  have m : dist a y ≤ r/2 := by rw [dist_comm]; exact mem_closedBall.mp t
  have b : ball a r ⊆ closedBall a (2*r) :=
    (ball_subset_ball (by linarith : r ≤ 2*r)).trans ball_subset_closedBall
  have q := from_real p (show 0 < 2*r*B by positivity) (f := fun v ↦ h v - h a)
    (fun v hv ↦ (u _ (b hv)).sub analyticAt_const) (sub_self _)
    (fun v hv ↦ by rw [Complex.sub_re,e,sub_zero]; exact real_bound u p e o.le l hv)
    (z := y) (by rw [mem_ball,dist_comm]; linarith)
  refine q.trans ((div_le_iff₀ (by linarith : 0 < r-dist a y)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ B*dist a y by positivity)]

end
end MandelbrotArea.LevelLog
