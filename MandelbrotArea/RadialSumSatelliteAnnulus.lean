module

public import MandelbrotArea.RadialSumSatelliteIdentity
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
# Dirichlet integral over all reciprocal images in one annulus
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

@[expose] public def band (t : ℝ) :=
  ball (0:ℂ) 1 \ ball 0 (1-t)

public lemma band_measurable (t : ℝ) : MeasurableSet (band t) :=
  MeasurableSet.diff measurableSet_ball measurableSet_ball

public lemma band_area (a : 0 ≤ t) (b : t ≤ 1) :
    volume (band t) ≤ ENNReal.ofReal (π*(2*t)) := by
  have k : volume (band t) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  have l : volume.real (band t) ≤ π*(2*t) := by
    unfold band
    rw [measureReal_sdiff (ball_subset_ball (sub_le_self _ a)) measurableSet_ball
      measure_ball_lt_top.ne,Univalent.Cut.ball_area _ zero_le_one,
      Univalent.Cut.ball_area _ (sub_nonneg.mpr b)]
    linarith only [mul_nonneg (sq_nonneg t) Real.pi_pos.le]
  rw [measureReal_def] at l
  exact (ENNReal.ofReal_toReal k).symm.le.trans (ENNReal.ofReal_le_ofReal l)

public lemma in_band (g : Ready U Q δ M) (x : Above Q) (a : z ∈ ball (0:ℂ) 1) :
    coord U x z ∈ band (span U Q) :=
  ⟨value_inside _ a,fun y ↦ (lower g x.property a).not_gt (mem_ball_zero_iff.mp y)⟩

/-- The annulus contains all the disjoint image charts simultaneously. -/
public theorem annular (g : Ready U Q δ M) (I : Finset (Above Q)) :
    (∑ i ∈ I, energy (coord U i)) ≤ ENNReal.ofReal (π*(2*span U Q)) := by
  let T := band (span U Q)
  have m := band_measurable (span U Q)
  have b := (joint g I).weighted_energy (G:=coord U)
    (φ:=T.indicator 1) (analytic U) (measurable_one.indicator m) (by
      intro i z l
      rw [indicator_of_mem (in_band g i l),Pi.one_apply,mul_one])
  rw [lintegral_indicator_one m,Nat.cast_one,one_mul] at b
  exact b.trans (band_area (span_pos _ g.cutoff).le g.small)

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
