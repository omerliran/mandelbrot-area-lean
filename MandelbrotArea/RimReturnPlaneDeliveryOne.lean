module

public import MandelbrotArea.RimReturnPlaneDeliverySpread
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
# Control near every isolated prefix point from one circle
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo
variable {Q : ℕ → ℕ → Prop}

/-- A single circle about the repeated position suffices at all isolated
prefix points simultaneously. The radii depend on the points, not on
the regular set or its initial compact seed. -/
public theorem one (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Focused (L:Filter ι) c κ₀ B T η Q x)
    (i : Isolated (Reach.clear (L:Filter ι) c κ₀) x) :
    ∃ r : ℝ, 0 < r ∧ sphere x r ⊆ Reach.clear (L:Filter ι) c κ₀ ∧
      ∀ y : ℂ, Isolated (Reach.clear (L:Filter ι) c κ₀) y → ∃ d : ℝ, 0 < d ∧
        ∀ {S W}, Flow (L:Filter ι) c κ₀ S W → sphere x r ⊆ S →
          closedBall y d \ {y} ⊆ W := by
  obtain ⟨r,u,K,J⟩ := shell s b ((h 1 one_pos).mono fun _ i ↦ i.1) i
  refine ⟨r,u,K,?_⟩
  intro y j
  have f : Reach.links (L:Filter ι) c κ₀ y x := by
    by_cases v : y = 0
    · subst y
      apply from_zero s b e
      intro ε d
      filter_upwards [h ε d] with v m
      obtain ⟨g,l,n,V,_,r⟩ := m
      exact ⟨g,l,V.first.trans_le V.last,V.strong,r⟩
    obtain ⟨δ,p,H⟩ := isolated_ordered L s b t e h i v j
    exact H.links s b p
  obtain ⟨d,p,A⟩ := f _ (half_pos u)
  obtain ⟨_,a,q,Y⟩ := j
  refine ⟨min d a, lt_min p q,?_⟩
  intro S W w H z m
  have h₀ := le_min_iff.mp (mem_closedBall.mp m.1)
  exact w.back ⟨Reach.more (J w H) (A z (dist_pos.mpr m.2) h₀.1),
    Y z (mem_closedBall.mpr h₀.2) m.2⟩

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
