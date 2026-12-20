module

public import MandelbrotArea.RimReturnPlaneOrderedRetrace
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
# A coverage theorem testing only the critical orbit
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

/-- With no coverage, arbitrarily accurate repetitions occur on one
excursion of the critical orbit. The clearance can be fixed before
choosing either the accuracy or the number of blocks to skip. -/
public theorem actual_repetition (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i)) :
    ∃ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S ∧ IsConnected S ∧ S.Nontrivial ∧
      ∀ x ∈ S, ∀ d : ℝ, 0 < d → ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε →
        ∀ J : ℕ, ∀ᶠ i in (L:Filter ι), retraces c (κ₀ i) x d α ε J := by
  obtain ⟨S,a,k,f,n,H⟩ := actual_trails L s h b t p w
  refine ⟨S,a,k,f,n,?_⟩
  intro x g d q
  have v := (Ultrafilter.frequently_iff_eventually.mp (w 1 one_pos)).mono fun _ i ↦ i.2.1
  obtain ⟨r,M,y,V⟩ := block_cap s v (a g)
  obtain ⟨α,e,F⟩ := H _ (lt_min y q)
  refine ⟨α,e,?_⟩
  intro ε l J
  obtain ⟨Q,Y⟩ := retrace_of_cap s x (min r d) l M J
  filter_upwards [V,F Q] with i U Z
  obtain ⟨j,_,b₀⟩ := Z x g
  obtain ⟨m,k₀,h₀,m₁,m₂,b₁⟩ := Y (U α _ (min_le_left ..) j) b₀
  have i₀ : closedBall (critical (κ₀ i) c*x) (‖critical (κ₀ i) c‖ * min r d) ⊆
      closedBall (critical (κ₀ i) c*x) (‖critical (κ₀ i) c‖ * d) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (min_le_right ..) (norm_nonneg _))
  exact ⟨m,k₀,h₀,i₀ m₁,i₀ m₂,b₁⟩

/-- A test solely on the critical orbit. No inverse, return count,
derivative scale or other starting orbit appears in the last hypothesis. -/
public theorem critical_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i))
    (h : ∀ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S → IsConnected S →
      S.Nontrivial → ∃ x ∈ S, ∃ d : ℝ, 0 < d ∧ ∀ α : ℝ, 0 < α →
        ∃ ε : ℝ, 0 < ε ∧ ∃ J : ℕ, ∃ᶠ i in (L:Filter ι),
          ¬retraces c (κ₀ i) x d α ε J) : Ample c := by
  by_contra u
  obtain ⟨S,a,k,f,n,H⟩ := actual_repetition L s u b t p w
  obtain ⟨x,m,d,v,y⟩ := h S a k f n
  obtain ⟨α,g,A⟩ := H x m d v
  obtain ⟨ε,q,J,z⟩ := y α g
  obtain ⟨_,y₀,m₀⟩ := (z.and_eventually (A ε q J)).exists
  exact y₀ m₀

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
