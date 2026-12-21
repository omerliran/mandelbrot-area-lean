module

public import MandelbrotArea.RadialSumPackingFoldGlobal
public import MandelbrotArea.RadialSumQuadraticGrammar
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
# Strict comparison of all generations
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

/-- Strict pointwise comparison of the two derivatives propagates
through the entire family of subdisks. -/
public lemma strict_base (F : Good f) (G : Good g)
    (h : ∀ z ∈ ball (0:ℂ) 1, ‖deriv f z‖ < ‖deriv g z‖) :
    cost f < cost g := by
  apply ENNReal.toReal_strict_mono G.finite
  have C : ContinuousOn (deriv g) (ball 0 1) :=
    fun z m ↦ (G.analytic z m).deriv.continuousAt.continuousWithinAt
  have H : ContinuousOn (fun z ↦ ENNReal.ofReal (‖deriv g z‖^2)) (ball 0 1) :=
    ENNReal.continuous_ofReal.comp_continuousOn (C.norm.pow 2)
  apply lintegral_strict_mono (by simp [NNReal.pi_ne_zero])
    (H.aemeasurable measurableSet_ball) F.finite
  filter_upwards [ae_restrict_mem measurableSet_ball] with z m
  have p := h z m
  have q := norm_nonneg (deriv f z)
  exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (q.trans_lt p))).mpr
    (pow_lt_pow_left₀ p q (by decide))

public theorem strict_levels (a : Scale s) (F : Good f) (G : Good g)
    (h : ∀ z ∈ ball (0:ℂ) 1, ‖deriv f z‖ < ‖deriv g z‖) (n : ℕ) :
    level s n f < level s n g := by
  induction n generalizing f g with
  | zero => exact strict_base F G h
  | succ n ih =>
    have K (v : Turn) : level s n (child s v f) < level s n (child s v g) := by
      apply ih (good_child a v F) (good_child a v G)
      intro z l
      have m := maps a v l
      rw [(child_deriv a v (F.analytic _ m).differentiableAt).deriv,
        (child_deriv a v (G.analytic _ m).differentiableAt).deriv,norm_mul,norm_mul (deriv g _)]
      apply mul_lt_mul_of_pos_right (h _ m)
      rw [norm_mul,norm_neg,unit_norm,mul_one,Complex.norm_real,
        Real.norm_of_nonneg (ratio_positive v).le]
      exact ratio_positive v
    exact (part a F n).tsum_lt_tsum (fun v ↦ (K v).le) (K halfTurn) (part a G n)

public theorem strict (a : Scale s) (e : 1 < s) (F : Good f) (G : Good g)
    (h : ∀ z ∈ ball (0:ℂ) 1, ‖deriv f z‖ < ‖deriv g z‖) :
    potential s f < potential s g :=
  (total a e F).1.tsum_lt_tsum (fun n ↦ (strict_levels a F G h n).le)
    (strict_levels a F G h 0) (total a e G).1

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
