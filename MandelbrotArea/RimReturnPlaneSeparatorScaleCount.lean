module

public import MandelbrotArea.RimReturnPlaneSeparatorOccupied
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
# A uniform count of exceptional dyadic bands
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

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

namespace Scale

@[expose] public def indices (c : ℂ) (B L A δ : ℝ) (m n : ℕ) : Finset ℕ :=
  (Finset.Icc m n).filter (bad c B L A δ)

public lemma member : i ∈ indices c B L A δ m n ↔ (m ≤ i ∧ i ≤ n) ∧ bad c B L A δ i := by
  simp only [indices,Finset.mem_filter,Finset.mem_Icc]

public theorem bounded_count (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (d₀ : 0 < δ) :
    ∃ g : ℕ, 0 < g ∧ ∀ {L : ℝ}, 1 < L → ∀ (A : ℝ) (N : ℕ), 0 < N →
      ∀ᶠ m : ℕ in atTop, (indices c B L A δ m (m*N)).card ≤ g := by
  obtain ⟨g,p,G⟩ := after_occupied s f b b d₀
  refine ⟨g,p,?_⟩
  intro L l A N e
  obtain ⟨n,V⟩ := eventually_atTop.mp (G l A N e)
  filter_upwards [eventually_ge_atTop n] with m a
  let F := indices c B L A δ m (m*N)
  change F.card ≤ g
  rcases F.eq_empty_or_nonempty with E|E
  · simp [E]
  let i := F.min' E
  have I : i ∈ F := F.min'_mem E
  obtain ⟨⟨u,_⟩,y⟩ := member.mp I
  have Q : F ⊆ Finset.Icc i (i+g-1) := by
    intro j J
    obtain ⟨⟨W,T⟩,X⟩ := member.mp J
    have D := V j (a.trans W) X i y.occupied
    have H : j < i+g := lt_of_not_ge fun U ↦
      (D U).not_ge (T.trans (Nat.mul_le_mul_right N u))
    exact Finset.mem_Icc.mpr ⟨F.min'_le j J,by omega⟩
  apply (Finset.card_le_card Q).trans
  rw [Nat.card_Icc]
  omega

public theorem count_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (d₀ : 0 < δ)
    (h : ∀ g : ℕ, 0 < g → ∃ L A : ℝ, 1 < L ∧ ∃ N : ℕ, 0 < N ∧
      ∃ᶠ m in atTop, g < (indices c B L A δ m (m*N)).card) : Ample c := by
  by_contra f
  obtain ⟨g,p,G⟩ := bounded_count s f b d₀
  obtain ⟨L,A,l,N,e,F⟩ := h g p
  obtain ⟨_,X,Y⟩ := (F.and_eventually (G l A N e)).exists
  exact X.not_ge Y

end Scale


end WeakReturn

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
