module

public import MandelbrotArea.RimReturnPlaneOrderedContact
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
# A single critical orbit for all the returning suffixes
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

/-- There is a *single* critical value for the entire list, with a
common time origin independent of the individual suffix lengths. -/
public theorem trail.stop (p : 0 < R)
    (b : blocked c z y n R) (h : trail c z y n R (N+1)) :
    ∃ j < n, critical j c ∈ ball y R ∧
      ∃ I ⊆ prior c y z n R, I.card = N+1 ∧
        ∀ i ∈ I, n-i ≤ j ∧ ‖deriv ((quad c)^[n-i]) ((quad c)^[i] z)‖ < 4 ∧
          ∃ g, Lift c g y (n-i) (250*R) ∧ g y = (quad c)^[i] z ∧
            g (critical j c) = critical (j-(n-i)) c := by
  obtain ⟨I,H,q,w⟩ := h
  have v : I.Nonempty := Finset.card_pos.mp (by omega)
  let a := I.min' v
  have m : a ∈ I := I.min'_mem v
  have t : a < n := Finset.mem_range.mp (Finset.mem_filter.mp (H m)).1
  obtain ⟨_,g,l,u⟩ := w a m
  have f := Continuation.recenter (z:=y) l p (by rw [dist_self];linarith)
  have B : blocked c z y ((n-a)+a) R := by rwa [Nat.sub_add_cancel t.le]
  obtain ⟨j,e,d,G,A,E,x,W,P⟩ := stop_root p f u B
  rw [Nat.sub_add_cancel t.le] at d E
  have Y : critical j c = x := by
    have Z := A.inv _ W
    rwa [P,← critical_eq] at Z
  subst x
  refine ⟨j,d,W,I,H,q,?_⟩
  intro i a₀
  have := I.min'_le i a₀
  have l₀ : i < n := Finset.mem_range.mp (Finset.mem_filter.mp (H a₀)).1
  have d₀ : n-i ≤ j := by unfold a at e;omega
  obtain ⟨h₁,G₁,L,V⟩ := w i a₀
  refine ⟨d₀,h₁,G₁,L,V,stop_agree p A E d.le W P L d₀ ?_⟩
  rwa [show n-(n-i)=i by omega]

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
