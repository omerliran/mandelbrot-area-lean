module

public import MandelbrotArea.RimReturnPlaneReachOrder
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
# All isolated positions are controlled by a single expanding collision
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
namespace Reach

open Duo
variable {Q : ℕ → ℕ → Prop}

/-- It suffices to handle one isolated limiting collision. Regularity near
that point transfers to every isolated position, including the origin. -/
public theorem all_isolated (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Focused (L:Filter ι) c κ₀ B T η Q x)
    (i : Isolated (clear (L:Filter ι) c κ₀) x)
    (f : filled (L:Filter ι) c κ₀ x)
    (j : Isolated (clear (L:Filter ι) c κ₀) y) : filled (L:Filter ι) c κ₀ y := by
  apply f.move j
  by_cases u : y = 0
  · subst y
    apply from_zero s b e
    intro ε d
    filter_upwards [h ε d] with v m
    obtain ⟨g,l,n,V,_,r⟩ := m
    exact ⟨g,l,V.first.trans_le V.last,V.strong,r⟩
  obtain ⟨δ,p,J⟩ := isolated_ordered L s b t e h i u j
  exact J.links s b p

public theorem all_repelling (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Focused (L:Filter ι) c κ₀ B T η Q x)
    (i : Isolated (clear (L:Filter ι) c κ₀) x) :
    ∃ G : ℂ → ℂ, ∃ R : ℝ,
      LocalReturn (postLimit (L:Filter ι) c κ₀) x G R ∧
      (1 < ‖deriv G 0‖ → ∀ y : ℂ, Isolated (clear (L:Filter ι) c κ₀) y →
        filled (L:Filter ι) c κ₀ y) := by
  obtain ⟨I,J,G,R,u,v,q,V,_⟩ := h.limit L s b t e
  refine ⟨G,R,q,fun d y j ↦ all_isolated L s b t e h i ?_ j⟩
  exact repelling s i ((v 1 one_pos).mono fun _ w ↦ w.2.1.last) u q V d

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
