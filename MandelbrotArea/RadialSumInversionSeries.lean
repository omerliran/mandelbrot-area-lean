module

public import MandelbrotArea.RadialSumInversionDeficit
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
# A single sum of Taylor squares with an exact deficit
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

public abbrev Index := ℕ ⊕ (Other × ℕ)

@[expose] public def term (f : ℂ → ℂ) (j : ℕ) := π*‖coeff f j‖^2/(j+1)

@[expose] public def entry (f : ℂ → ℂ) : Index → ℝ :=
  Sum.elim (term (pull outer f)) (fun x ↦ term (pull (inner x.1) f) x.2)

public lemma term_nn (f : ℂ → ℂ) (j : ℕ) : 0 ≤ term f j := by unfold term;positivity

public lemma entry_nn (f : ℂ → ℂ) (x : Index) : 0 ≤ entry f x := by
  cases x <;> exact term_nn _ _

public lemma test_analytic (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (p : AnalyticOnNhd ℂ u (ball 0 1)) (h : MapsTo u (ball 0 1) (closedBall 0 1)) :
    AnalyticOnNhd ℂ (pull u f) (ball 0 1) :=
  fun z H ↦ (p z H).deriv.mul ((a _ (h H)).comp (p z H))

public lemma bergman_eq (p : AnalyticOnNhd ℂ f (ball 0 1)) :
    mass f = ∑' j, ENNReal.ofReal (term f j) := bergman p

public theorem assemble (a : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    mass f = (∑' x : Index, ENNReal.ofReal (entry f x)) + portion f exceptional := by
  rw [balance,Summable.tsum_sum (f:=fun x ↦ ENNReal.ofReal (entry f x))
    ENNReal.summable ENNReal.summable]
  apply congrArg (· + portion f exceptional)
  apply congrArg₂ (· + ·)
  · exact bergman_eq (test_analytic a outer_analytic outer_maps)
  change _ = ∑' x : Other × ℕ, ENNReal.ofReal (term (pull (inner x.1) f) x.2)
  rw [ENNReal.tsum_prod (f:=fun i j ↦ ENNReal.ofReal (term (pull (inner i) f) j))]
  exact tsum_congr fun i ↦ bergman_eq (test_analytic a (inner_analytic i) (inner_maps i))

public theorem series (a : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (entry f) ((mass f).toReal - (portion f exceptional).toReal) := by
  have h := finite_mass a
  rw [assemble a,ENNReal.add_ne_top] at h
  rw [assemble a,ENNReal.toReal_add h.1 h.2,add_sub_cancel_right,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  simpa only [ENNReal.toReal_ofReal (entry_nn _ _)] using (ENNReal.summable_toReal h.1).hasSum

public theorem equality (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (n : ¬EqOn f 0 (closedBall 0 1)) :
    (∑' x, entry f x) = (mass f).toReal ↔ volume exceptional = 0 := by
  have h := finite_mass a
  rw [assemble a,ENNReal.add_ne_top] at h
  rw [(series a).tsum_eq,sub_eq_self,ENNReal.toReal_eq_zero_iff,
    or_iff_left h.2,deficit_zero a n]
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
