module

public import MandelbrotArea.RimReturnPlaneSurvivorRim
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
# Disjoint centers from differences of critical visit times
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


/-- Only differences of two critical visit times to the observation
disk matter. No restriction is made on other returns. -/
@[expose] public def separate (c y z : ℂ) (n : ℕ) (R : ℝ) :=
  ∀ i j : ℕ, i < j → j < n →
    critical i c ∈ ball y (1024*R) → critical j c ∈ ball y (1024*R) →
    (quad c)^[i+(n-j)] z ∉ ball y (1024*R) ∧
    (quad c)^[j-i] y ∉ ball y (1024*R)

/-- A direct two-sided sufficient test at the endpoint. -/
public theorem by_gaps (h : ∀ a : ℕ, 0 < a → a < n →
    (quad c)^[a] z ∉ ball y (1024*R) ∧ (quad c)^[a] y ∉ ball y (1024*R)) :
    separate c y z n R :=
  fun i j u v _ _ ↦ ⟨(h (i+(n-j)) (by omega) (by omega)).1,(h (j-i) (by omega) (by omega)).2⟩

public structure Encounter (c y z : ℂ) (n : ℕ) (R : ℝ) (i : ℕ) (g : ℂ → ℂ) (v : ℂ) : Prop where
  branch : ∃ f, BranchAt c y R i f g
  time : i < n
  orbit : g 0 = (quad c)^[n-i] z
  inside : v ∈ Renorm.disk
  hits : g v = c
  rim : 1-‖v‖ ≤ (1/10^25)^2

public lemma Encounter.post (h : Encounter c y z n R i g v) : critical i c ∈ ball y (1024*R) := by
  obtain ⟨_,a⟩ := h.branch
  rw [critical_eq]
  exact a.inside ⟨_,h.inside,h.hits⟩

public theorem Encounter.both (a : separate c y z n R) (h : Encounter c y z n R i g v)
    (b : Encounter c y z n R j f w) (t : i < j) :
    f 0 ∉ g '' Renorm.disk ∧ g 0 ∉ f '' Renorm.disk := by
  obtain ⟨u,p⟩ := a i j t b.time h.post b.post
  obtain ⟨_,H⟩ := h.branch
  obtain ⟨_,J⟩ := b.branch
  constructor
  · intro e
    apply u
    rw [iterate_add_apply,← b.orbit]
    exact H.inside e
  intro e
  apply p
  have W := J.inside e
  rw [← Nat.sub_add_cancel t.le,iterate_add_apply,H.center] at W
  exact W

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
