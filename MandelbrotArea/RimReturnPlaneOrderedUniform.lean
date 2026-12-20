module

public import MandelbrotArea.RimReturnPlaneOrderedSufficient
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
# Control at all but countably many positions with no collision assumption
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
/-- A normalized observation scale. The returned inverse covers a
disk of radius 250 times the observation radius. -/
@[expose] public def Works (c : ℂ) (k : ℕ) (o : ℂ) (r α : ℝ) (N : ℕ) :=
  ∀ z : ℂ, ∀ n : ℕ, 0 < n →
    let u := critical k c
    let y := (quad c)^[n] z
    y ∈ closedBall (u*o) (‖u‖*r) →
    (∀ i < n, α*‖u‖ ≤ ‖(quad c)^[i] z‖) →
    sparse (past c y z n (‖u‖*r)) (times c y n (‖u‖*r)) N →
    ∃ G, Lift c G y n (250*(‖u‖*r)) ∧ G y = z

/-- This result does not require a pair of close critical values, a
velocity hypothesis or a return-time bound. -/
public theorem countable (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (h : ∀ i, Shielded c (κ₀ i) B) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ o ∉ E, ∀ α : ℝ, 0 < α → ∀ N : ℕ,
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in (L:Filter ι), Works c (κ₀ i) o r α N := by
  let l : Filter ι := L
  let E := postLimit l c κ₀ \ deepLimit l c κ₀
  refine ⟨insert 0 E,(shallow_countable L s b h).insert 0,?_⟩
  intro o u α a N
  obtain ⟨A,_,H⟩ := sufficient b a N
  have O : o ≠ 0 := fun m ↦ u (Or.inl m)
  have F : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in (L:Filter ι), ∀ j : ℕ,
      dist (Moment.point c (κ₀ i) j) o ≤ ρ → After c (κ₀ i) A j := by
    by_cases K : o ∈ postLimit l c κ₀
    · have D : o ∈ deepLimit l c κ₀ := by_contra fun v ↦ u (Or.inr ⟨K,v⟩)
      exact D.2.2 A
    obtain ⟨ρ,M,V⟩ := not_forall.mp K |>.imp fun _ g ↦ not_imp.mp g
    refine ⟨ρ,M,?_⟩
    filter_upwards [Ultrafilter.eventually_not.mpr V] with i t j p
    exact (t ⟨j,p⟩).elim
  obtain ⟨ρ,p,v⟩ := F
  let r := min ρ ‖o‖ / 1025
  have P : 0 < r := by have := norm_pos_iff.mpr O;unfold r;positivity
  have T : 1025*r = min ρ ‖o‖ := by unfold r;ring
  refine ⟨r,P,?_⟩
  filter_upwards [v] with i m z n n₀
  exact H s (h i) P (T.le.trans (min_le_right ..)) n₀
    (fun j t ↦ m _ (t.trans (T.le.trans (min_le_left ..))))

/-- At a strong revisit, one observation radius works for all fixed
clearances and all finite bounds on past matches. -/
public theorem uniform [l.NeBot] (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (h : Duo.Fine l c κ₀ B T η)
    (g : o ∈ Reach.clear l c κ₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ α : ℝ, 0 < α → ∀ N : ℕ, ∀ᶠ i in l,
      Works c (κ₀ i) o r α N := by
  obtain ⟨ρ,p,F⟩ := h.after s b t e g
  obtain ⟨R,d,H⟩ := g
  let r := min R ρ/1025
  have P : 0 < r := by unfold r;positivity
  have E : 1025*r = min R ρ := by unfold r; ring
  have q : 1025*r ≤ ‖o‖ := E.le.trans ((min_le_left _ _).trans H.exists.choose_spec.1)
  refine ⟨r,P,?_⟩
  intro α a N
  obtain ⟨A,_,Z⟩ := sufficient b a N
  filter_upwards [F A,h 1 one_pos] with v f w z n n₀
  exact Z s w.1 P q n₀ (fun j g ↦ f j (g.trans (E.le.trans (min_le_right ..))))

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
