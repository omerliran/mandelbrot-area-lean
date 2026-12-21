module

public import MandelbrotArea.RadialSumAnnulusBranch
public import MandelbrotArea.RadialSumAnnulusFamily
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

import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-!
# The full Taylor sum of logarithmic multiplier changes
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

/-- The target integral costs only a factor linear in the period,
even though the outer radius of the annulus is exponential. -/
public theorem logarithmic {h : ι → Edge} (a : Injective h) (l : ∀ i, period (h i).1 = p) :
    Summable (fun x : ι × ℕ ↦ mode (height (h x.1)) x.2) ∧
      (∑' x : ι × ℕ, mode (height (h x.1)) x.2) ≤
        2*p*Real.log 4*Arithmetic.count p := by
  have k := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  refine energy_family (G:=height ∘ h) (fun _ ↦ height_analytic _) (by positivity) ?_
  intro F
  have v : Valence F (raw ∘ h) (Arithmetic.count p) := by
    apply Valence.relabel _ a
    apply raw_valence
    intro e m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact l i
  refine (v.weighted_energy (G:=height ∘ h) (fun _ ↦ raw_analytic _)
    (density_measurable (4^p)) (fun i _ ↦ height_density _ (l i))).trans_eq ?_
  rw [density_total,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

public theorem log_total (p : ℕ) :
    Summable (fun x : Layer p × ℕ ↦ mode (height x.1.val) x.2) ∧
      (∑' x : Layer p × ℕ, mode (height x.1.val) x.2) ≤
        2*p*Real.log 4*Arithmetic.count p :=
  logarithmic (h:=fun i : Layer p ↦ i.val) Subtype.val_injective (fun i ↦ i.property)

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
