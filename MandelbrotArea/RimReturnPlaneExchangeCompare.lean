module

public import MandelbrotArea.RimReturnPlaneExchangeSheet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Transport between two sets of equal area on one inverse branch
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
@[expose] public def density (F g : ℂ → ℂ) (z : ℂ) :=
  ‖deriv g z‖^2*‖F (g z)‖

@[expose] public def Flat (F g : ℂ → ℂ) (V : Set ℂ) : Prop :=
  ∀ z ∈ V, ∀ w ∈ V, 10000*density F g z ≤ 10001*density F g w

public lemma Trip.change (h₁ : Trip c U V k g) (i : IntegrableOn F U)
    (q : MeasurableSet E) (a : E ⊆ V) :
    IntegrableOn (density F g) E ∧
      (∫ z in g '' E, ‖F z‖) = ∫ z in E, density F g z := by
  have d (z) (m : z ∈ E) := (h₁.ana z (a m)).differentiableAt
  have f : ∀ z ∈ E, HasFDerivWithinAt g (fderiv ℝ g z) E z :=
    fun z m ↦ ((d z m).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have b := h₁.inj.mono a
  have y := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume q f b
    (fun z ↦ ‖F z‖)).mp ((i.mono_set (h₁.start.mono_left a).image_subset).norm)
  have p (z) (m : z ∈ E) :
      |(fderiv ℝ g z).det| • ‖F (g z)‖ = density F g z := by
    rw [Complex.fderiv_det (d z m),abs_sq,smul_eq_mul,density]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume q f b]
  exact ⟨y.congr (ae_restrict_of_forall_mem q p),setIntegral_congr_fun q p⟩

public lemma average_compare {φ : ℂ → ℝ} (q : MeasurableSet A₁) (p : MeasurableSet A₂)
    (f : volume A₁ ≠ ⊤) (u : volume.real A₁ = volume.real A₂) (t : 0 < volume.real A₁)
    (i : IntegrableOn φ A₁) (j : IntegrableOn φ A₂)
    (d : ∀ z ∈ A₁, ∀ w ∈ A₂, 10000*φ z ≤ 10001*φ w) :
    10000*(∫ z in A₁, φ z) ≤ 10001*(∫ z in A₂, φ z) := by
  have h (w) (m : w ∈ A₂) : 10000*(∫ z in A₁, φ z) ≤ volume.real A₁*(10001*φ w) := by
    have a := setIntegral_mono_on (i.const_mul 10000) (integrableOn_const f) q
      (fun z n ↦ d z n w m)
    rwa [integral_const_mul,setIntegral_const,smul_eq_mul] at a
  have v : volume A₂ ≠ ⊤ := by
    intro l
    rw [u,measureReal_def,l,ENNReal.toReal_top] at t
    exact lt_irrefl _ t
  have a := setIntegral_mono_on (integrableOn_const v) ((j.const_mul 10001).const_mul _) p h
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_const_mul,← u] at a
  exact le_of_mul_le_mul_left a t

public theorem Trip.compare (h₁ : Trip c U V k g) (i : IntegrableOn F U)
    (q : MeasurableSet A₁) (p : MeasurableSet A₂)
    (f : volume A₁ ≠ ⊤) (u : volume.real A₁ = volume.real A₂) (t : 0 < volume.real A₁)
    (a : A₁ ⊆ V) (b : A₂ ⊆ V) (d : Flat F g V) :
    10000*(∫ z in g '' A₁, ‖F z‖) ≤ 10001*(∫ z in g '' A₂, ‖F z‖) := by
  obtain ⟨x,y⟩ := h₁.change i q a
  obtain ⟨l,w⟩ := h₁.change i p b
  rw [y,w]
  exact average_compare q p f u t x l (fun z m v n ↦ d _ (a m) _ (b n))

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
