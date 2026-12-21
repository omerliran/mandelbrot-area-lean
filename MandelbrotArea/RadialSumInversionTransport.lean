module

public import MandelbrotArea.RadialSumInversionExterior
public import MandelbrotArea.RadialSumInversionPush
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
# The two types of analytic charts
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

public theorem along (a : AnalyticOnNhd ℂ u S) (j : InjOn u S)
    (p : MeasurableSet S) (d : u '' S ⊆ disk.valᶜ)
    (f : ℂ → ℂ) : portion f (u '' S) =
      ∫⁻ z in S, ENNReal.ofReal (‖pull (flip ∘ u) f z‖^2) := by
  unfold portion
  rw [area_change a j p]
  apply setLIntegral_congr_fun p
  intro z h
  have k := analytic (d (mem_image_of_mem _ h))
  simp only [pull,deriv_comp z k.differentiableAt (a z h).differentiableAt,
    comp_apply,mul_assoc,mul_left_comm]

public theorem exterior_mass (f : ℂ → ℂ) :
    portion f MandelbrotArea.Mᶜ = mass (pull outer f) := by
  have t : param '' punctured ⊆ disk.valᶜ := by
    rw [param_image]
    exact compl_subset_compl.mpr (disk_in.trans all_subset)
  rw [← param_image,along param_analytic param_inj punctured_measurable t,
    mass,← Measure.restrict_congr_set (ae_remove (ball (0:ℂ) 1))]
  apply setLIntegral_congr_fun punctured_measurable
  intro z h
  have E : outer =ᶠ[𝓝 z] flip ∘ param :=
    (isOpen_compl_singleton.eventually_mem (x:=z) (show z ∈ ({0}:Set ℂ)ᶜ from h.2)).mono
      fun _ g ↦ flip_eq g
  simp only [pull,E.deriv_eq,E.eq_of_nhds]

public theorem inner_mass (i : Other) (f : ℂ → ℂ) :
    portion f i.val.val = mass (pull (flip ∘ extended i.val) f) := by
  have h : extended i.val '' ball 0 1 ⊆ disk.valᶜ := by
    rw [image]
    exact fun _ h ↦ (parts i h).2
  rw [← image,along (dirichlet _) (one_to_one _) measurableSet_ball h];rfl
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
