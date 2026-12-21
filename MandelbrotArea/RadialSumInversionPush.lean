module

public import MandelbrotArea.RadialSumInversionDomain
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
# A change of area under inversion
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

public lemma ae_remove (s : Set ℂ) : (s \ {0}) =ᵐ[volume] s := by
  apply ae_eq_set.mpr
  constructor
  · rw [sdiff_eq_empty.mpr sdiff_subset,measure_empty]
  apply measure_mono_null _ (measure_singleton (0:ℂ))
  exact fun _ h ↦ by_contra fun e ↦ h.2 ⟨h.1,e⟩

public lemma ae_fill : flip '' disk.valᶜ =ᵐ[volume] ball (0:ℂ) 1 := by
  rw [fill]
  apply (ae_remove _).trans
  apply ae_eq_set.mpr
  rw [closedBall_sdiff_ball,sdiff_eq_empty.mpr ball_subset_closedBall,
    measure_empty,Measure.addHaar_sphere]
  exact ⟨rfl,rfl⟩

public lemma analytic (h : c ∈ disk.valᶜ) : AnalyticAt ℂ flip c := by
  have e : AnalyticAt ℂ scale c :=
    analyticAt_const.mul (analyticAt_id.add analyticAt_const)
  exact e.inv (nonzero h)

public lemma derivative (h : c ∈ disk.valᶜ) :
    deriv flip c = -4*flip c^2 := by
  have d : HasDerivAt scale 4 c := by
    simpa only [mul_one,scale] using! (((hasDerivAt_id' c).add_const 1).const_mul 4)
  change deriv scale⁻¹ c = _
  rw [(d.inv (nonzero h)).deriv,flip,inv_pow,div_eq_mul_inv]

/-- Squared norm on the unit disk, with Lebesgue area. -/
@[expose] public def mass (f : ℂ → ℂ) :=
  ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (‖f z‖^2)

@[expose] public def pull (u f : ℂ → ℂ) (c : ℂ) := deriv u c * f (u c)

@[expose] public def portion (f : ℂ → ℂ) (S : Set ℂ) :=
  ∫⁻ c in S, ENNReal.ofReal (‖pull flip f c‖^2)

public theorem area_change (a : AnalyticOnNhd ℂ u S) (j : InjOn u S)
    (p : MeasurableSet S) (f : ℂ → ℂ) :
    (∫⁻ z in u '' S, ENNReal.ofReal (‖f z‖^2)) =
      ∫⁻ z in S, ENNReal.ofReal (‖pull u f z‖^2) := by
  have y : ∀ z ∈ S, HasFDerivWithinAt u (fderiv ℝ u z) S z :=
    fun z h ↦ ((a z h).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume p y j]
  apply setLIntegral_congr_fun p
  intro z h
  simp only [Complex.fderiv_det (a z h).differentiableAt,abs_sq,
    ← ENNReal.ofReal_mul (sq_nonneg _),pull,norm_mul,mul_pow]

public theorem full (f : ℂ → ℂ) : portion f disk.valᶜ = mass f := by
  unfold portion mass
  rw [← area_change (fun _ h ↦ analytic h) flip_injective.injOn
    (component_open disk.property).measurableSet.compl f,Measure.restrict_congr_set ae_fill]
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
