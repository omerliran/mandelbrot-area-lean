module

public import MandelbrotArea.RadialSumContactCost
public import MandelbrotArea.RadialSumContactShift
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
# The exact endpoint constant for all Taylor cutoffs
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

public lemma boundary_quotient (y : f 1 = 0) (p : 0 ≤ u) (l : u < 1) :
    (f u).re/(1-u^2) = -(dslope f 1 u).re/(1+u) := by
  have a := sub_smul_dslope f 1 u
  rw [smul_eq_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_one,y,sub_zero] at a
  rw [← a,Complex.re_ofReal_mul]
  have b : 0 < 1-u^2 := by nlinarith only [p,l]
  field_simp
  ring

public lemma finite (h : AnalyticOnNhd ℂ f (ball 0 1)) (v : AnalyticOnNhd ℂ g (ball 0 1))
    (d : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖^2 ≤ (f z).re)
    (a : AnalyticAt ℂ f 1) (y : f 1 = 0) (K : Finset ℕ) :
    ∑ j ∈ K, ‖cumulative g j‖^2 ≤ -(deriv f 1).re/2 := by
  have u := v 0 (mem_ball_self one_pos)
  have m : ContinuousAt (fun r : ℝ ↦ ∑ j ∈ K, ‖coeff (primitive g r) j‖^2) 1 :=
    (continuous_finsetSum _ (fun j _ ↦ (continuous_discount u j).norm.pow 2)).continuousAt
  have q : ContinuousAt (fun r : ℝ ↦ (dslope f 1 r).re) 1 :=
    Complex.continuous_re.continuousAt.comp
      ((a.dslope (c:=1)).continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt
        Complex.ofReal_one)
  have w : ContinuousAt (fun r : ℝ ↦ -(dslope f 1 r).re/(1+r)) 1 :=
    q.neg.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have k := le_of_tendsto_of_tendsto (m.continuousWithinAt (s:=Iio 1))
    (w.continuousWithinAt (s:=Iio 1)) (by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds one_pos)]
        with r r1 r0
      exact (fixed h v d (le_of_lt r0) r1 K).trans_eq (boundary_quotient y (le_of_lt r0) r1))
  simpa only [undiscount u,Complex.ofReal_one,dslope_same,one_add_one_eq_two] using k

/-- A boundary derivative controls the sum over every cutoff simultaneously.
The majorant is required to continue at one point only. -/
public theorem total (h : AnalyticOnNhd ℂ f (ball 0 1)) (v : AnalyticOnNhd ℂ g (ball 0 1))
    (d : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖^2 ≤ (f z).re)
    (a : AnalyticAt ℂ f 1) (y : f 1 = 0) :
    Summable (fun j ↦ ‖cumulative g j‖^2) ∧
      (∑' j, ‖cumulative g j‖^2) ≤ -(deriv f 1).re/2 := by
  have b := finite h v d a y
  have s := summable_of_sum_range_le (fun n ↦ sq_nonneg ‖cumulative g n‖)
    (fun n ↦ b (Finset.range n))
  exact ⟨s,s.tsum_le_of_sum_le b⟩

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
