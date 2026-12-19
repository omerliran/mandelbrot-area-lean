module

public import MandelbrotArea.RimReturnExteriorMass
public import MandelbrotArea.RimReturnPlaneTaylorCoverage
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
# Reverse mass control for first returns into an arbitrary measurable target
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
public lemma byTime (p : 0 < n) (v : x ∈ U) (t : (quad c)^[n] x ∈ E)
    (d : ∀ j, 0 < j → j < n → (quad c)^[j] x ∉ U) :
    x ∈ source c U E := by
  cases n with
  | zero => omega
  | succ n => exact ⟨v,n,t,fun j q ↦ d (j+1) (Nat.succ_pos _) (by omega)⟩

public lemma apart (a : E ⊆ U) (b : V ⊆ U) (q : Disjoint E V) :
    Disjoint (source c U E) (source c U V) := by
  apply Set.disjoint_left.mpr
  intro z w y
  obtain ⟨i,p,f,d⟩ := Exterior.Sweep.first w
  obtain ⟨j,t,g,e⟩ := Exterior.Sweep.first y
  rcases lt_trichotomy i j with l | rfl | l
  · exact e i p l (a f)
  · exact Set.disjoint_left.mp q f g
  exact d j t l (b g)

public theorem reverse (e : ‖c‖ ≤ 2) (b : Budget c 0 F X)
    (m : MeasurableSet U) (d : U ⊆ ball (0:ℂ) 4) (q : MeasurableSet E) (a : E ⊆ U) :
    (∫ z in source c U E, ‖F z‖) ≤ (∫ z in E, ‖F z‖) + X := by
  have j : source c U (U \ E) ⊆ U \ source c U E :=
    fun _ p ↦ ⟨p.1,fun t ↦ Set.disjoint_left.mp
      (apart a sdiff_subset disjoint_sdiff_right) t p⟩
  have y := (Exterior.Sweep.sweep e b m d (m.diff q)
    (sdiff_subset (s:=U) (t:=E))).trans
    (add_le_add_left (setIntegral_mono_set (b.integrable.mono_set (sdiff_subset.trans d)).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ h ↦ j h)) X)
  rw [setIntegral_sdiff q (b.integrable.mono_set d).norm a,
    setIntegral_sdiff (measured c m q) (b.integrable.mono_set d).norm inter_subset_left] at y
  linarith only [y]

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
