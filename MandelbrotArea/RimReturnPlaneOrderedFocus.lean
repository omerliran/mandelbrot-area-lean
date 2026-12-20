module

public import MandelbrotArea.RimReturnPlaneOrderedPrefix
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
# Selecting a strong revisit without a time or derivative hypothesis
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
open Duo
/-- A slow collision with a bounded number of visits through the second
visit is automatically a strong collision at an isolated limiting position. -/
public theorem trial_focus (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i)) :
    ∃ θ : ℝ, ∃ x : ℂ, ∃ Q : ℕ → ℕ → Prop, 0 < θ ∧ x ≠ 0 ∧
      Isolated (Reach.clear (L:Filter ι) c κ₀) x ∧
      Focused (L:Filter ι) c κ₀ B (T+1) θ Q x := by
  obtain ⟨r,θ,M,d,v,H⟩ := prefix_floor b (show 1 ≤ T+1 by linarith) (half_pos p) N
  let Q := fun k i ↦ (visits c k k (Moment.point c k i) r).card ≤ M
  have U (ε : ℝ) (l : 0 < ε) : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧
      ∃ j k, Revisit c (κ₀ i) j k (T+1) θ ε ∧ Q (κ₀ i) j := by
    let a := min 1 (min (ε/2) (R/2))
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp (w a
      (by unfold a;positivity))] with z W
    obtain ⟨_,h,i,j,y,u,m,g,o,f,n,_⟩ := W
    have X := post_size (mem_visits.mpr ⟨u.le,f⟩) g (show a ≤ 1 from min_le_left _ _)
    have Y := post_size (mem_visits.mpr ⟨m,n⟩) g (show a ≤ 1 from min_le_left _ _)
    have A : a ≤ ε/2 := (min_le_right ..).trans (min_le_left ..)
    have C : a ≤ R/2 := (min_le_right ..).trans (min_le_right ..)
    have K : visits c (κ₀ z) i (Moment.point c (κ₀ z) i) (R/2) ⊆ visits c (κ₀ z) j y R := by
      intro q e
      obtain ⟨q₀,q₁⟩ := mem_visits.mp e
      exact mem_visits.mpr ⟨q₀.trans u.le,(dist_triangle _ (Moment.point c (κ₀ z) i) _).trans
        (by linarith only [q₁,f,C])⟩
    obtain ⟨I,V⟩ := H s h (u.le.trans m) X ((Finset.card_le_card K).trans o)
    exact ⟨h,i,j,⟨u,m,V i (mem_visits.mpr ⟨u.le.trans m,(dist_self _).le.trans d.le⟩),X,Y,
      (dist_triangle_right _ _ y).trans (by linarith only [f,n,A])⟩,I⟩
  obtain ⟨x,_,J⟩ := Duo.focus L U
  have X := J.nonzero s b
  obtain ⟨ρ,q,P⟩ := Duo.isolated L X (half_pos d) (Duo.local_bound d J)
  exact ⟨θ,x,Q,v,X,⟨J.missing,ρ,q,fun z m n ↦ P z (dist_pos.mpr n) (mem_closedBall.mp m)⟩,J⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
