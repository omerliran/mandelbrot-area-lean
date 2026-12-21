module

public import MandelbrotArea.RadialSumPackedInherited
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
# An iterated absolutely convergent expansion of the unweighted sum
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


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

public theorem inherited_series (a : Scale s) (e : Edge) :
    HasSum (incoming s e) (inherited s e:ℂ) := by
  have h := Moments.dirichlet e.1
  rw [inherited,← recover a (child_analytic a _ h),
    eq_on a (density_eq a e.2 h),mul]
  exact (push a e.1 (insert s e.2) (continuous_insert _ _) (maps a _)).mul_left _

@[expose] public def before (s : ℝ) : ↑components → ℕ × ℕ → ℂ :=
  Function.extend target (incoming s) (fun _ ↦ 0)

@[expose] public def delta (s : ℝ) (U : ↑components) (x : ℕ × ℕ) :=
  term s U x - before s U x

public theorem delta_named (a : Scale s) (b : Named (s:ℂ)) (U : ↑components) (x : ℕ × ℕ) :
    Named (delta s U x) := by
  apply named_sub (term_named a b _ _)
  rw [before]
  by_cases h : U ∈ range target
  · obtain ⟨e,rfl⟩ := h
    rw [Affine.distinct.extend_apply]
    exact incoming_named a b _ _
  rw [Function.extend_apply' _ _ _ h]
  exact named_zero

public theorem delta_sum (a : Scale s) (U : ↑components) :
    HasSum (delta s U) (change s U:ℂ) := by
  rw [change,Complex.ofReal_sub]
  apply (actual a U).sub (g:=before s U)
  rw [before]
  by_cases h : U ∈ range target
  · obtain ⟨e,rfl⟩ := h
    rw [at_child,Affine.distinct.extend_apply]
    exact inherited_series a e
  rw [at_primitive _ h,Function.extend_apply' _ _ _ h,Complex.ofReal_zero]
  exact hasSum_zero

public theorem unweighted (a : Scale s) (e : 1 < s) :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ∑' U, ∑' x, delta s U x := by
  rw [radial a e,Complex.ofReal_tsum]
  simp_rw [(delta_sum a _).tsum_eq]

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
