module

public import MandelbrotArea.RimReturnPlaneLagFactors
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
# Expansion is equivalent to a local count, and infinite order suffices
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

public theorem infinite_count (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (e : 0 < η)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (ν₀ i) (σ₀ i) T η ε)
    (v : Tendsto (fun i ↦ dyn c (σ₀ i)/dyn c (ν₀ i)) l (𝓝 a))
    (y : a ≠ 0) (Z : ∀ n : ℕ, 0 < n → a^n ≠ 1) :
    ∃ R : ℝ, ∃ N : ℕ, 0 < R ∧ ∀ᶠ i in l,
      (Moment.visits c (κ₀ i) (κ₀ i) (Moment.point c (κ₀ i) (ν₀ i)) R).card ≤ N := by
  obtain ⟨d,N,p,U⟩ := prior b t e y Z
  obtain ⟨r,_,J,o,_,G⟩ := prefix_floor b t p N
  refine ⟨r,J,o,?_⟩
  filter_upwards [h d p,(exit_limit s b h v).eventually (closedBall_mem_nhds a p)]
    with i W D
  exact (G s W.1 (W.2.first.le.trans W.2.last) W.2.bounded
    (U s W.1 W.2 (mem_closedBall.mp D))).1

/-- A bound before the first visit is enough for expansion.
Conversely every expanding limit forces a local bound all the
way through the shielded orbit. -/
public theorem count_iff (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (e : 0 < η) [l.NeBot]
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (ν₀ i) (σ₀ i) T η ε)
    (v : Tendsto (fun i ↦ dyn c (σ₀ i)/dyn c (ν₀ i)) l (𝓝 a)) :
    1 < ‖a‖ ↔ ∃ R : ℝ, ∃ N : ℕ, 0 < R ∧ ∀ᶠ i in l,
      (Moment.visits c (κ₀ i) (κ₀ i) (Moment.point c (κ₀ i) (ν₀ i)) R).card ≤ N := by
  constructor
  · intro A
    have Z : ∀ m : ℕ, 0 < m → a^m ≠ 1 := by
      intro m q M
      have G := one_lt_pow₀ A q.ne'
      rw [← norm_pow,M,norm_one] at G
      exact G.false
    exact infinite_count s b t e h v (norm_pos_iff.mp (one_pos.trans A)) Z
  rintro ⟨R,N,p,F⟩
  obtain ⟨d,r,V⟩ := bounded_expansion s b t e p N
  apply lt_of_lt_of_le (lt_add_of_pos_right (1:ℝ) r)
  apply ge_of_tendsto v.norm
  filter_upwards [h d r,F] with i W J
  rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _))]
  exact V W.1 W.2 J

/-- A strong collision of infinite-order limiting derivative
necessarily expands. This has no local count or timing hypothesis. -/
public theorem infinite_order (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (e : 0 < η) [l.NeBot]
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (ν₀ i) (σ₀ i) T η ε)
    (v : Tendsto (fun i ↦ dyn c (σ₀ i)/dyn c (ν₀ i)) l (𝓝 a))
    (y : a ≠ 0) (Z : ∀ n : ℕ, 0 < n → a^n ≠ 1) :
    1 < ‖a‖ := by
  exact (count_iff s b t e h v).mpr (infinite_count s b t e h v y Z)

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
