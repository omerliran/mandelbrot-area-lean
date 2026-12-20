module

public import MandelbrotArea.RadialSumQuadraticReach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
# Identifying the true inverse multiplier throughout an interior disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

public theorem reach_control (h : Contact U V v.val (orderOf v.val) R)
    (a : 0 ≤ r) (p : r < 1) (d : 4/(1-r)*ratio v ≤ 1) (e : z ∈ reach r) :
    ‖R z-v.val‖ ≤ 8/(1-r)*ratio v := by
  have b := sub_pos.mpr p
  have t := ratio_positive v
  rcases reach_cases p e with rfl|⟨u,_⟩
  · rw [h.attachment,sub_self,norm_zero]
    positivity
  have l := mul_le_mul_of_nonneg_right (reach_transition h a p e) t.le
  rw [mul_comm _ (ratio v)] at l
  refine (transition_room h u (l.trans d)).trans ?_
  calc
    _ ≤ 2*(4/(1-r)*ratio v) := by gcongr
    _ = _ := by ring

public lemma reach_analytic (h : Contact U V v.val (orderOf v.val) R) (p : r < 1) :
    AnalyticOnNhd ℂ R (reach r) := by
  intro z e
  rcases reach_cases p e with rfl|⟨l,_⟩
  · exact h.regular
  exact h.analytic _ l

public theorem reach_chart (h : Contact U V v.val (orderOf v.val) R)
    (a : 0 ≤ r) (p : r < 1) (d : 4/(1-r)*ratio v ≤ 1)
    (g : Collar U δ) (b : 8/(1-r)*ratio v ≤ δ) :
    EqOn (extended U ∘ R) (extended V) (reach r) := by
  have G : AnalyticOnNhd ℂ (extended U ∘ R) (reach r) := by
    intro z e
    have j := norm_le_norm_sub_add (R z) v.val
    rw [unit_norm] at j
    have m : R z ∈ closedBall (0:ℂ) (1+δ) := mem_closedBall_zero_iff.mpr
      (by linarith only [j,reach_control h a p d e,b])
    exact (g.analytic _ m).comp (reach_analytic h p _ e)
  have A : AnalyticOnNhd ℂ (extended V) (reach r) := by
    intro z e
    rcases reach_cases p e with rfl|⟨l,_⟩
    · exact at_circle V norm_one.le
    exact at_circle V (mem_ball_zero_iff.mp l).le
  exact G.eqOn_of_preconnected_of_eventuallyEq A (reach_connected a) (reach_root _) h.near

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
