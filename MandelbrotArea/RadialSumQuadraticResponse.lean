module

public import MandelbrotArea.RadialSumQuadraticRecover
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
# A positive-real interpolation of each forced term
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

/-- The choice of branch is made once per attachment. -/
@[expose] public def parentBranch (U : ↑components) (v : Turn) :=
  Classical.choose (contact U v)

public lemma branch_contact (U : ↑components) (v : Turn) :
    Contact U (target (U,v)) v.val (orderOf v.val) (parentBranch U v) :=
  Classical.choose_spec (contact U v)

@[expose] public def rootWeight (U : ↑components) (v : Turn) :=
  ‖velocity (target (U,v)) 1‖^2

@[expose] public def response (U : ↑components) (v : Turn) (z : ℂ) :=
  profile v (parentBranch U v) z * (rootWeight U v:ℂ)

public lemma root_weight (U : ↑components) (v : Turn) :
    rootWeight U v = discount 4 v*‖velocity U v.val‖^2 := by
  rw [rootWeight,child_speed,mul_pow,ratio_power]

public lemma weight_bound (h : Envelope U M) (v : Turn) :
    rootWeight U v ≤ discount 4 v*M^2 := by
  rw [root_weight]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.2 v).1 _)
    (by unfold discount; positivity)

public lemma weight_summable (U : ↑components) : Summable (rootWeight U) := by
  obtain ⟨M,e⟩ := envelope_exists U
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (weight_bound e)
    ((discount_sum (by decide : 3 ≤ 4)).summable.mul_right (M^2))

public lemma response_zero (U : ↑components) (v : Turn) :
    response U v 0 = rootWeight U v := by simp [response,profile]

public lemma response_root (U : ↑components) (v : Turn) :
    response U v 1 = forcedTerm U v := by
  rw [response,profile_root (branch_contact U v)]
  rfl

public lemma response_analytic (U : ↑components) (v : Turn) :
    AnalyticAt ℂ (response U v) 1 ∧ AnalyticOnNhd ℂ (response U v) (ball 0 1) := by
  obtain ⟨a,b⟩ := profile_regular (branch_contact U v)
  exact ⟨a.mul analyticAt_const,fun z h ↦ (b z h).mul analyticAt_const⟩

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
