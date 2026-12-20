module

public import MandelbrotArea.RimReturnPlaneSeparatorPortion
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
# A nonconstant phase limit from two strong endpoints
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
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}


/-- A nonconstant analytic limit on the initial component for every
controlled segment. -/
public theorem Portion.active (L : Ultrafilter ι) (s : InfiniteReturns c)
    (e : 0 < η)
    (w : ∀ᶠ i in (L:Filter ι), Portion c (κ₀ i) (I₀ i) (ν₀ i) B T η) :
    let Y := segment c κ₀ ν₀ (mark c κ₀ I₀)
    (0:ℂ) ∈ sheet (L:Filter ι) Y ∧
    ∃ f, SheetMap f (sheet (L:Filter ι) Y) ∧
      ∀ z ∈ sheet (L:Filter ι) Y,
        Regular (L:Filter ι) Y f z ∧
        Regular (L:Filter ι) (deriv ∘ Y) (deriv f) z := by
  intro Y
  have m : (0:ℂ) ∈ sheet (L:Filter ι) Y := by
    refine mem_connectedComponentIn ⟨ball 0 η,ball_mem_nhds _ e,2,?_⟩
    filter_upwards [w] with i h z g
    change ‖segment c κ₀ ν₀ (mark c κ₀ I₀) i z‖ ≤ 2
    rw [segment,returns,mark,start_scale s]
    exact h.cap z (mem_ball_zero_iff.mp g)
  obtain ⟨f,g,V⟩ := sheet_limit L (show ∀ i, AnalyticOnNhd ℂ (Y i) univ from entire _ _ _ _)
  refine ⟨m,f,⟨sheet_open,isPreconnected_connectedComponentIn,g,?_⟩,V⟩
  by_contra! H
  have J : f =ᶠ[𝓝 0] fun _ ↦ f 0 :=
    (sheet_open.eventually_mem m).mono fun z l ↦ H z l 0 m
  have Q : deriv f 0 = 0 :=
    ((hasDerivAt_const (0:ℂ) (f 0)).congr_of_eventuallyEq J).deriv
  have P := ((V 0 m).2.comp (I:=id) (Z:=fun _ ↦ (0:ℂ)) tendsto_id
    tendsto_const_nhds).norm
  have X := ge_of_tendsto P (b:=η) (by
    filter_upwards [w] with i h
    change η ≤ ‖deriv (segment c κ₀ ν₀ (mark c κ₀ I₀) i) 0‖
    rw [slope_at s,mark,start_scale s,mul_zero,add_zero]
    exact h.gain)
  rw [Q,norm_zero] at X
  exact e.not_ge X

/-- A nonconstant analytic limit on the initial component for every
strong segment on a shielded scale. -/
public theorem active (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ᶠ i in (L:Filter ι), Ends c (κ₀ i) (I₀ i) (ν₀ i) B T η) :
    let Y := segment c κ₀ ν₀ (mark c κ₀ I₀)
    (0:ℂ) ∈ sheet (L:Filter ι) Y ∧
    ∃ f, SheetMap f (sheet (L:Filter ι) Y) ∧
      ∀ z ∈ sheet (L:Filter ι) Y,
        Regular (L:Filter ι) Y f z ∧
        Regular (L:Filter ι) (deriv ∘ Y) (deriv f) z := by
  obtain ⟨d,p,H⟩ := portions s b t e
  exact Portion.active L s p (w.mono (fun _ a ↦ H a))

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
