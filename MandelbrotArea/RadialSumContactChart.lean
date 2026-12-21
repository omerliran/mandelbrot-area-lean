module

public import MandelbrotArea.RadialSumContactAll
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

import Mathlib.Analysis.Complex.Poisson
/-!
# From the logarithm to actual child parameters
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

namespace Spread
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Prefix
variable {u : ℝ}

public lemma log_change (e : Edge) (h : z ∈ ball (0:ℂ) 1) :
    Complex.exp (height e z) = raw e z/e.2.val := by
  have l := (Classical.choose_spec (log_exists e)).2.2.2.2
  have t : raw e 1 = e.2.val := (branch_contact e.1 e.2).attachment
  rw [height,Complex.exp_sub,← height_eq e h,← show raw e 1 = Complex.exp (branchLog e 1)
    from l.eq_of_nhds,t]

public lemma log_motion (a : High.Ready U Q δ M) (l : Q ≤ (orderOf v.val:ℝ))
    (h : z ∈ ball (0:ℂ) 1) :
    ‖parentBranch U v z-v.val‖ ≤ 2*‖height (U,v) z‖ := by
  rcases le_total ‖height (U,v) z‖ 1 with k|k
  · have p := Complex.norm_exp_sub_one_le k
    rw [log_change _ h] at p
    have y : ‖raw (U,v) z/v.val-1‖ = ‖parentBranch U v z-v.val‖ := by
      rw [← div_self (parent_nonzero (branch_contact U v)),← sub_div,norm_div,unit_norm,div_one]
      rfl
    exact y.symm.trans_le p
  · exact ((High.reach a l h).2.trans a.small).trans (by linarith only [k])

@[expose] public def offset (V : ↑components) (z : ℂ) := extended V z-extended V 1

public lemma motion (a : High.Ready U Q δ M) (l : Q ≤ (orderOf v.val:ℝ))
    (h : z ∈ ball (0:ℂ) 1) :
    ‖offset (target (U,v)) z‖ ≤ 2*M*‖height (U,v) z‖ := by
  have r := branch_contact U v
  have p := r.near.eq_of_nhds
  rw [comp_apply,r.attachment] at p
  have y := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun _ t ↦ (a.analytic _ t).differentiableAt) a.slope (convex_closedBall _ _)
    (a.base v) (High.image a l h)
  rw [offset,← High.identity a l h,comp_apply,← p]
  apply y.trans
  rw [mul_comm (2:ℝ) M,mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_motion a l h) a.positive.le

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
