module

public import MandelbrotArea.RadialSumPackingCollar
public import MandelbrotArea.RadialSumAnnulusMeasure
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

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

/-!
# A common annulus for all sufficiently high orders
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

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}

namespace High
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

/-- A dimensionless collar width valid simultaneously for the child
transitions with relative order at least Q. -/
@[expose] public def span (U : ↑components) (Q : ℝ) :=
  2 * Renorm.Packing.cap (period U) / Q

public abbrev Above (Q : ℝ) := {v : Turn // Q ≤ (orderOf v.val:ℝ)}

public structure Ready (U : ↑components) (Q δ M : ℝ) : Prop extends BoundedCollar U δ M where
  cutoff : 0 < Q
  small : span U Q ≤ 1
  deep : span U Q ≤ δ

public lemma span_pos (U : ↑components) (p : 0 < Q) : 0 < span U Q :=
  div_pos (mul_pos (by norm_num) (Renorm.Packing.cap_pos (period_pos _))) p

public theorem ready (g : BoundedCollar U δ M) : ∀ᶠ Q in atTop, Ready U Q δ M := by
  have t : Tendsto (span U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,t.eventually_lt_const one_pos,t.eventually_lt_const g.pos]
    with Q p a b
  exact ⟨g,p,a.le,b.le⟩

public lemma child (U : ↑components) (v : Turn) :
    Child U (target (U,v)) v.val (orderOf v.val) :=
  attaches U (branch_contact U v).many

public lemma reach (g : Ready U Q δ M) (l : Q ≤ (orderOf v.val:ℝ))
    (b : z ∈ ball (0:ℂ) 1) :
    ‖parentBranch U v z‖ ≤ 2 ∧ ‖parentBranch U v z-v.val‖ ≤ span U Q := by
  have j := (div_le_iff₀ g.cutoff).mp g.small
  rw [one_mul] at j
  obtain ⟨x,y⟩ := Renorm.Packing.absolute_disk (child U v) (branch_contact U v) b (j.trans l)
  refine ⟨x,(le_div_iff₀' g.cutoff).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans y

public lemma lower (g : Ready U Q δ M) (l : Q ≤ (orderOf v.val:ℝ))
    (b : z ∈ ball (0:ℂ) 1) :
    1-span U Q ≤ ‖value (U,v) z‖ := by
  have t := Renorm.Packing.reciprocal_floor (child U v) (branch_contact U v) b
  have p := Renorm.Packing.cap_pos (period_pos U)
  rw [sub_le_comm,span,le_div_iff₀' g.cutoff]
  have k := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr
    (mem_ball_zero_iff.mp (value_inside (U,v) b)).le)
  exact k.trans (t.trans (by linarith))

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
