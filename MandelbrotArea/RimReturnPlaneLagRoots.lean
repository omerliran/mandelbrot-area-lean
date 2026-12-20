module

public import MandelbrotArea.RimReturnPlaneLagDichotomy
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
# Neutral collisions have root of unity multipliers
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

/-- At unit modulus all limiting multipliers are roots of unity.
There is no assumption that the limiting critical orbit is discrete. -/
public theorem neutral (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) [l.NeBot]
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (ν₀ i) (σ₀ i) T η ε)
    (v : Tendsto (fun i ↦ dyn c (σ₀ i)/dyn c (ν₀ i)) l (𝓝 a))
    (p : ‖a‖ = 1) : ∃ n : ℕ, 0 < n ∧ a^n = 1 := by
  by_contra! w
  exact p.not_gt (infinite_order s b t e h v (norm_pos_iff.mp (by rw [p]; exact one_pos)) w)

public theorem classify (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (e : 0 < η)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (ν₀ i) (σ₀ i) T η ε) :
    ∃ a : ℂ, Tendsto (fun i ↦ dyn c (σ₀ i)/dyn c (ν₀ i)) (L:Filter ι) (𝓝 a) ∧
      ((1 < ‖a‖ ∧ ∃ R : ℝ, ∃ N : ℕ, 0 < R ∧ ∀ᶠ i in (L:Filter ι),
        (Moment.visits c (κ₀ i) (κ₀ i) (Moment.point c (κ₀ i) (ν₀ i)) R).card ≤ N) ∨
      ((∃ n : ℕ, 0 < n ∧ a^n = 1) ∧
        ∀ R : ℝ, 0 < R → ∀ N : ℕ, ∀ᶠ i in (L:Filter ι),
          N < (Moment.visits c (κ₀ i) (ν₀ i) (Moment.point c (κ₀ i) (ν₀ i)) R).card)) := by
  obtain ⟨a,u,v,_⟩ := slope_limit L s b t e h
  refine ⟨a,v,?_⟩
  rcases u.eq_or_lt with D|D
  · right
    refine ⟨neutral s b t e h v D.symm,?_⟩
    intro R p N
    obtain ⟨d,r,U⟩ := prefix_count s b t p N
    have W : ‖a‖ < 1+d := by linarith only [D,r]
    filter_upwards [h d r,v.norm.eventually (gt_mem_nhds W)] with i H V
    by_contra! Q
    apply V.not_ge
    rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _))]
    exact U H.1 H.2.first H.2.last H.2.bounded Q H.2.gap
  exact Or.inl ⟨D,(count_iff s b t e h v).mp D⟩

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
