module

public import MandelbrotArea.RadialSumInversionBalance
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A single nonzero analytic weight detects exceptional area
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



variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}
namespace Moments
variable {l : ℕ} {w₀ : ℝ}
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

public lemma finite_mass (a : AnalyticOnNhd ℂ f (closedBall 0 1)) : mass f ≠ ⊤ := by
  have y : IntegrableOn (fun z ↦ ‖f z‖^2) (closedBall 0 1) :=
    (a.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  exact (y.mono_set ball_subset_closedBall).lintegral_lt_top.ne

public lemma finite_zeros (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (n : ¬EqOn f 0 (closedBall 0 1)) :
    {c ∈ exceptional | pull flip f c = 0}.Finite := by
  have t := (a.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_closedBall (0:ℂ) (1:ℝ)).isPreconnected).resolve_left n
  have y := (isCompact_closedBall (0:ℂ) 1).finite_sdiff_of_mem_codiscreteWithin t
  apply (y.preimage flip_injective.injOn).subset
  rintro c ⟨p,h⟩
  have e := exceptional_out p
  have d : deriv flip c ≠ 0 := by
    rw [derivative e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (inv_ne_zero (nonzero e)))
  exact ⟨(maps e).1,fun g ↦ g ((mul_eq_zero.mp h).resolve_left d)⟩

public lemma deficit_zero (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (n : ¬EqOn f 0 (closedBall 0 1)) :
    portion f exceptional = 0 ↔ volume exceptional = 0 := by
  have y : ContinuousOn (pull flip f) exceptional := by
    intro c h
    have q := exceptional_out h
    have u := analytic q
    exact (u.deriv.mul ((a _ (maps q).1).comp u)).continuousAt.continuousWithinAt
  have u : ContinuousOn (fun c ↦ ENNReal.ofReal (‖pull flip f c‖^2)) exceptional := by
    intro x h
    exact ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt ((y x h).norm.pow 2)
  rw [portion,setLIntegral_eq_zero_iff' exceptional_measurable (u.aemeasurable exceptional_measurable)]
  constructor
  · intro z
    rw [ae_iff] at z
    refine measure_mono_null ?_ (measure_union_null z ((finite_zeros a n).measure_zero volume))
    intro c h
    by_cases b : pull flip f c = 0
    · exact Or.inr ⟨h,b⟩
    have d : 0 < ‖pull flip f c‖^2 := sq_pos_of_pos (norm_pos_iff.mpr b)
    exact Or.inl fun t ↦ (ENNReal.ofReal_pos.mpr d).ne' (t h)
  intro u
  rw [ae_iff]
  exact measure_mono_null (fun c h ↦ by_contra fun j ↦ h fun p ↦ False.elim (j p)) u
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
