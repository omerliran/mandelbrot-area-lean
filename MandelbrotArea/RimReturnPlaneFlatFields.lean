module

public import MandelbrotArea.RimReturnPlaneFlatColumn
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
# Test fields for velocity differences and logarithmic rates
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

public theorem from_budget (Ω : Source c k r ρ A B δ)
    (l : i ≤ k) (y : j ≤ k) (m : 1 ≤ R) (v : 0 ≤ X)
    (q : Budget c (velocity c i - velocity c j)
      (fun z ↦ Ratio.field c i z - Ratio.field c j z) X) :
    Column c k R (velocity c i - velocity c j) (Duo.difference c k i j) X := by
  refine ⟨v,fun z d ↦ (Polar.Controlled.first Ω.returns l z d).sub
    (Polar.Controlled.first Ω.returns y z d),?_,_,q,?_⟩
  · intro z g
    exact ((Moment.simple Ω l 0).sub (Moment.simple Ω y 0)).analytic _ m _ (Moment.window_iff.mp g)
  intro z _
  simp only [Duo.difference,Moment.part,Moment.corrected,zoom,div_eq_mul_inv]
  ring

public theorem close (Ω : Source c k r ρ A B δ)
    (l : i ≤ k) (y : j ≤ k) (m : 1 ≤ R) (J : Moment.fraction c i j ≤ 1/2) :
    Column c k R (velocity c i - velocity c j) (Duo.difference c k i j)
      (40*π*Real.sqrt (Moment.fraction c i j)) := by
  exact from_budget Ω l y m (by positivity) (Duo.change_cost Ω.returns l y J)

public theorem logarithmic (Ω : Source c k r ρ A B δ)
    (l : n ≤ k) (g : Chain c n β₀) (m : 1 ≤ R) (t : 1 ≤ T)
    (q : ‖Moment.point c k n‖ ≤ T) (w : 0 < η) (h : η ≤ ‖dyn c (n+1)‖) :
    Column c k R (rate c n) (Moment.corrected c k (form c n β₀) (rate c n))
      (max 1 (FlightCut.cap (FlightResponse.slice A R/T) η)) := by
  obtain ⟨p,y⟩ := FlightResponse.slice_pos Ω.norm m
  have u := (FlightResponse.allowance Ω.norm m p y).1
  refine ⟨zero_le_one.trans (le_max_left ..),Polar.Controlled.second Ω.returns l g,?_,_,
    (FlightCut.earlier Ω p u l g).increase ((Exchange.cost Ω p t q w h).trans (le_max_right ..)),?_⟩
  · intro z j
    exact (Moment.double Ω l g 0).analytic _ m _ (Moment.window_iff.mp j)
  intro z j
  simp only [Moment.corrected,zoom]
  rw [FlightResponse.adjusted_eq Ω m p y j l β₀]

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
