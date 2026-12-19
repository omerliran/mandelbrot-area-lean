module

public import MandelbrotArea.RimReturnPlanePolarMask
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
# The exact singularities of the corrected orbit fields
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- Multiplying out the local order-two poles suffices on each disk. -/
@[expose] public def Controlled (c : ℂ) (k : ℕ) (F : ℂ → ℂ) :=
  ∀ x : ℂ, ∀ r : ℝ, Clears (localPoles c k x r) (closedBall x r) F

public lemma Controlled.scalar (h : Controlled c k F) (a : ℂ) :
    Controlled c k (fun z ↦ a * F z) := fun x r ↦ (h x r).scalar a

public lemma Controlled.column (s : InfiniteReturns c) (v : i ≤ k) (a b : ℕ → ℂ) :
    Controlled c k (FlightResponse.polesAt c k i a b) := by
  intro x r
  apply Clears.sum (I:=Finset.range i)
    (Y:=fun j z ↦ FlightResponse.kernel (a j) (b j) (critical k c*z/critical j c))
  intro j m
  rw [convert_pair _ _ (s.no_center j) (s.no_center k)]
  exact Clears.pair (includes ((Finset.mem_range.mp m).le.trans v)) _ _

public lemma Controlled.center (c : ℂ) (k : ℕ) (a b : ℂ) :
    Controlled c k (fun z ↦ a/z^2+b/z) := by
  intro x r
  have H := Clears.pair (S:=closedBall x r) (A₀:=localPoles c k x r)
      (x:=0) (fun _ ↦ Finset.mem_insert_self ..) a b
  unfold Moment.pair at H
  simpa only [sub_zero] using H

public lemma Controlled.first (s : InfiniteReturns c) (v : i ≤ k) :
    Controlled c k (Moment.part c k i) := by
  intro x r
  have h := Controlled.column s v (FlightResponse.line c k i) 0 x r
  have g := Controlled.center c k 0 (critical k c/critical i c) x r
  unfold Moment.part Moment.corrected
  simpa only [FlightResponse.identity s,zero_div,zero_add]
    using h.add g

public lemma Controlled.second (s : InfiniteReturns c) (v : i ≤ k) (g : Chain c i β₀) :
    Controlled c k (Moment.corrected c k (form c i β₀) (rate c i)) := by
  intro x r
  have h := Controlled.column s v (FlightResponse.residueColumn c k β₀)
    (FlightResponse.squareColumn c k) x r
  have f := Controlled.center c k 2 (critical k c/critical i c) x r
  unfold Moment.corrected
  simpa only [FlightResponse.form_identity s g] using h.add f

public theorem controlled_before (s : InfiniteReturns c)
    (u : i ≤ k) (v : j ≤ k) (w : n ≤ k) (g : Chain c n β₀) (a : ℂ) :
    Controlled c k (before c k i j n a β₀) := fun x r ↦
  ((Controlled.first s u x r).sub (Controlled.first s v x r)).sub
    ((Controlled.second s w g x r).scalar a)

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
