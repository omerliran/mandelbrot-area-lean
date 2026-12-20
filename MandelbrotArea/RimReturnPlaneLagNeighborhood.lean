module

public import MandelbrotArea.RimReturnPlaneLagAutomatic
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
# A neighborhood in which every return is strong and expanding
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

/-- A small disk about an expanding pair contains only strong visits.
Every two of its visits are uniformly expanding in time order. -/
public theorem neighborhood (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (r : 1 < A) :
    ∃ δ θ : ℝ, ∃ N : ℕ, 0 < δ ∧ 0 < θ ∧
    ∀ {k i j : ℕ}, Shielded c k B → Revisit c k i j T η δ →
      A*‖dyn c i‖ ≤ ‖dyn c j‖ →
      let I := Moment.visits c k k (Moment.point c k i) δ
      I.card ≤ N ∧ (∀ l ∈ I, θ ≤ ‖dyn c (l+1)‖) ∧
      ∀ l ∈ I, ∀ n ∈ I, l < n → (1+θ)*‖dyn c l‖ ≤ ‖dyn c n‖ := by
  obtain ⟨d,M,p,F⟩ := expanding_count s b t e r
  obtain ⟨a,h,N,v,u,H⟩ := prefix_floor b t p M
  obtain ⟨w,q,G⟩ := prefix_count s b (show 1 ≤ T+1 by linarith only [t]) (half_pos v) N
  let δ := min (min d 1) (min (a/2) (w/2))
  have z : δ ≤ d := (min_le_left ..).trans (min_le_left ..)
  have Y : δ ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  have l : δ ≤ a/2 := (min_le_right ..).trans (min_le_left ..)
  have j₀ : δ ≤ w/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,min h w,N,by unfold δ; positivity,lt_min u q,?_⟩
  intro k i j S P V
  have Z := F S (P.relax z) V
  have J := P.first.le.trans P.last
  have E : (Moment.visits c k i (Moment.point c k i) d).card ≤ M := by
    refine le_trans (Finset.card_le_card ?_) Z
    intro n x
    exact mem_visits.mpr ⟨(mem_visits.mp x).1.trans J,(mem_visits.mp x).2⟩
  obtain ⟨B₁,B₂⟩ := H s S J P.bounded E
  let I := Moment.visits c k k (Moment.point c k i) δ
  have W : I ⊆ Moment.visits c k k (Moment.point c k i) a :=
    Duo.smaller (by linarith only [l,v])
  refine ⟨(Finset.card_le_card W).trans B₁,
    fun n y ↦ (min_le_left ..).trans (B₂ n (W y)),?_⟩
  intro m g n y C
  obtain ⟨_,D⟩ := mem_visits.mp g
  obtain ⟨u₀,Q⟩ := mem_visits.mp y
  have K : (Moment.visits c k m (Moment.point c k m) (a/2)).card ≤ N := by
    refine le_trans (Finset.card_le_card ?_) B₁
    intro l₀ X
    obtain ⟨g₀,q₀⟩ := mem_visits.mp X
    exact mem_visits.mpr ⟨by omega,(dist_triangle _ (Moment.point c k m) _).trans (by linarith only [D,l,q₀])⟩
  exact (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_right h w) 1)
    (norm_nonneg _)).trans (G S C u₀ (post_size g P.bounded Y) K
      ((dist_triangle_right _ _ (Moment.point c k i)).trans (by linarith only [D,Q,j₀])))

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
