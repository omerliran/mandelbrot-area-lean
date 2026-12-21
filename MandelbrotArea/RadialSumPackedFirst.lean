module

public import MandelbrotArea.RadialSumPackedStart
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
# Explicit zeta evaluations of the four lowest moments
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

public lemma frequency_zero (h : 3 ≤ p) :
    frequency p 0 = mass p := by
  have e := zeta_pos (by omega : 1 < p)
  simp only [frequency,divisorial,ite_true,mass]
  field_simp

public lemma frequency_one (p : ℕ) : frequency p 1 = cosine p := by
  simp [frequency,divisorial,cosine]

public theorem constant_entry (q : Scale s) :
    entry s 0 0 = (π:ℂ) / (1 - (mass 4:ℂ)) := by
  rw [solve q]
  simp [box,Finset.range_one,origin,matrix,scalar,radialPart,frequency_zero (by decide : 3 ≤ 4),binomial]

public theorem linear_entry (q : Scale s) :
    entry s 1 0 = (((cosine 4 - s*cosine 6:ℝ):ℂ)*entry s 0 0) /
      (1 - ((s*cosine 6:ℝ):ℂ)) := by
  rw [solve q]
  have B : (box 1 0).erase (1,0) = {(0,0)} := by decide
  rw [B,Finset.sum_singleton]
  norm_num [origin,matrix,scalar,radialPart,binomial,frequency_one]

public theorem other_entry (q : Scale s) :
    entry s 0 1 = entry s 1 0 := by
  rw [linear_entry q,solve q]
  have B : (box 0 1).erase (0,1) = {(0,0)} := by decide
  rw [B,Finset.sum_singleton]
  norm_num [origin,matrix,scalar,radialPart,binomial,frequency_one]

public theorem square_entry (q : Scale s) :
    entry s 1 1 = ((π:ℂ)/2 + ((mass 4-2*s*mass 6+s^2*mass 8:ℝ):ℂ) * entry s 0 0 +
      2*((s*mass 6-s^2*mass 8:ℝ):ℂ) * entry s 1 0) / (1-((s^2*mass 8:ℝ):ℂ)) := by
  rw [solve q]
  have B : (box 1 1).erase (1,1) = {(0,0),(0,1),(1,0)} := by decide
  rw [B]
  norm_num [Finset.sum_insert,origin,matrix,scalar,radialPart,binomial,other_entry q,
    frequency_zero (show 3 ≤ 4 by decide),frequency_zero (show 3 ≤ 6 by decide),
    frequency_zero (show 3 ≤ 8 by decide)]
  ring

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
