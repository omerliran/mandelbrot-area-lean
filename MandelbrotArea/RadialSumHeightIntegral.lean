module

public import MandelbrotArea.RadialSumHeightCut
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
# Measuring a level set through a smaller window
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

namespace Spread
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

variable {e : Edge} {h g₀ : ℂ → ℂ}

/-- Use a positive harmonic detector on any measurable window containing
the whole excursion. The integral may be taken over the smaller window. -/
public lemma charge {X : Type} [MeasurableSpace X] {μ : Measure X} {T N : Set X}
    {g : X → ℂ} (m : MeasurableSet T) (n : MeasurableSet N)
    (k : μ N ≠ ∞) (a : T ⊆ N) (h : IntegrableOn g N μ)
    (p : ∀ x ∈ N, 0 ≤ (g x).re) (v : ∀ x ∈ T, 1 ≤ 2*(g x).re) :
    μ.real T ≤ 2*(∫ x in N, g x ∂μ).re := by
  have b : IntegrableOn (fun x ↦ 2*(g x).re) N μ :=
    Integrable.const_mul h.re 2
  have l : IntegrableOn (fun _ : X ↦ (1:ℝ)) T μ :=
    (integrableOn_const k).mono_set a
  have d := setIntegral_mono_on l (b.mono_set a) m v
  have y := setIntegral_mono_set b
    ((ae_restrict_iff' n).mpr (ae_of_all _ (fun x r ↦ mul_nonneg (by norm_num) (p x r))))
    (ae_of_all μ (fun _ r ↦ a r))
  have w := d.trans y
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_const_mul,show (∫ x in N, (g x).re ∂μ) = (∫ x in N, g x ∂μ).re from integral_re h] at w
  exact w

public lemma measurable_level {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℂ} {U : Set X} (a : IsOpen U)
    (v : ContinuousOn f U) (s : ℝ) :
    MeasurableSet {x | x ∈ U ∧ s ≤ ‖f x‖} := by
  have h := a.measurableSet.diff (v.norm.isOpen_inter_preimage a (isOpen_Iio (a:=s))).measurableSet
  convert h using 1
  ext x
  simp only [mem_ofPred,Set.mem_sdiff,mem_inter_iff,mem_preimage,mem_Iio,not_and,not_lt]
  tauto

@[expose] public def detector (e : Edge) (s : ℝ) (z : ℂ) := gate s (height e z)

public lemma analytic_detector (e : Edge) (u : 0 < s) :
    AnalyticOnNhd ℂ (detector e s) (ball 0 1) := by
  intro z h
  have a := height_analytic e z h
  exact a.div (analyticAt_const.add a) (denom u (height_strip e h).1)

public lemma detector_cap (e : Edge) (u : 0 < s) (h : z ∈ ball (0:ℂ) 1) :
    ‖detector e s z‖ ≤ 1 := unit u (height_strip e h).1

end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
