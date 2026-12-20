module

public import MandelbrotArea.RimReturnPlaneLagNeighborhood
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
# Coverage from relative motion at expanding collisions without counting visits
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

/-- Coverage from expanding collisions. There is no count, shrinking
scale, or time-margin assumption. Comparisons of the parameter
velocities need only be made on pairs passing the strength and
expansion thresholds. -/
public theorem coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (r : 1 < A)
    (h : ∀ θ : ℝ, 0 < θ → ∃ R : ℝ, 0 < R ∧
      ∀ ε : ℝ, 0 < ε → ∃ k i j : ℕ, Shielded c k B ∧ Revisit c k i j T η ε ∧
        A*‖dyn c i‖ ≤ ‖dyn c j‖ ∧
        let I := Moment.visits c k j (Moment.point c k i) R
        ∀ l ∈ I, ∀ n ∈ I, l < n → θ ≤ ‖dyn c (l+1)‖ → θ ≤ ‖dyn c (n+1)‖ →
          (1+θ)*‖dyn c l‖ ≤ ‖dyn c n‖ →
          ‖velocity c l - velocity c n‖ ≤ ε*scaleRate c l n) :
    Ample c := by
  obtain ⟨δ,θ,N,p,v,F⟩ := neighborhood s b t e r
  obtain ⟨R,y,H⟩ := h θ v
  apply Bridge.coverage s b t (lt_min p y) (N:=N)
  intro ε u
  obtain ⟨d,q,G⟩ := automatic s b T η u
  obtain ⟨k,i,j,S,W,K,U⟩ := H _ (lt_min (lt_min p q) u)
  obtain ⟨Z,X,V⟩ := F S (W.relax ((min_le_left ..).trans (min_le_left ..))) K
  have Y : Moment.visits c k j (Moment.point c k i) (min δ R) ⊆
      Moment.visits c k k (Moment.point c k i) δ := by
    intro n a
    obtain ⟨l,h⟩ := mem_visits.mp a
    exact mem_visits.mpr ⟨l.trans W.last,h.trans (min_le_left ..)⟩
  refine ⟨k,G S (W.relax ((min_le_left ..).trans (min_le_right ..))),S,i,j,
    Moment.point c k i,W.first,W.last,W.bounded,(Finset.card_le_card Y).trans Z,
    (dist_self _).le.trans u.le,W.gap.trans (min_le_right ..),?_⟩
  intro l a n w j
  exact (U l (Duo.smaller (min_le_right ..) a) n (Duo.smaller (min_le_right ..) w)
    j (X l (Y a)) (X n (Y w)) (V l (Y a) n (Y w) j)).trans
      (mul_le_mul_of_nonneg_right (min_le_right ..) ((norm_nonneg _).trans (le_max_left ..)))

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
