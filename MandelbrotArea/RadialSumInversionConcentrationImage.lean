module

public import MandelbrotArea.RadialSumInversionConcentrationRelative
public import MandelbrotArea.RadialSumInversionLedger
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

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The full and inverted areas of a parameter region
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

namespace Concentration
variable {P₁ : Polynomial ℂ} {Z₁ : Set ℂ}

public lemma within (g : Region E) : flip '' E ⊆ closedBall (0:ℂ) 1 := by
  rintro _ ⟨a,h,rfl⟩
  exact (maps (g.avoids h)).1

public lemma measurable (g : Region E) : MeasurableSet (flip '' E) :=
  g.measurable.image_of_continuousOn_injOn
    (fun _ h ↦ (analytic (g.avoids h)).continuousAt.continuousWithinAt) flip_injective.injOn

public theorem image_mass (g : Region E) (P : Polynomial ℂ) :
    (portion (value P) E).toReal = ∫ z in flip '' E, ‖value P z‖^2 := by
  unfold portion
  rw [← area_change (fun _ h ↦ analytic (g.avoids h)) flip_injective.injOn
    g.measurable (value P),integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun _ ↦ sq_nonneg _)) (energy P (within g)).aestronglyMeasurable]

public theorem area (g : Region E) : volume.real (flip '' E) = 16*data E 0 := by
  let p : Polynomial ℂ := 1
  have q : value p = testPower 0 := by ext; simp [value,p,testPower]
  have a := image_mass g p
  rw [q,power_portion g] at a
  simpa [testPower] using a.symm

public lemma size (g : Region E) :
    volume.real E /1296 ≤ volume.real (flip '' E) := by
  rw [area g,data,Nat.zero_add]
  have q : IntegrableOn (fun _ ↦ (1/144:ℝ)^2) E := integrableOn_const g.finite
  have y := setIntegral_mono_on q (g.integrable 2) g.measurable
    (fun _ b ↦ pow_le_pow_left₀ (by norm_num) (g.bounds b).1 2)
  rw [setIntegral_const,smul_eq_mul] at y
  linarith only [y]
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
