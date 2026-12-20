module

public import MandelbrotArea.RimReturnPlaneBridgeScale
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
# Uniform inverse branches at every clear point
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

/-- Over every clear point a fixed disk size works for every
orbit segment whose last point is nearby. Its start is unrestricted,
and no upper bound on its duration is imposed. -/
public theorem over (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (j : o ∈ Reach.clear (L:Filter ι) c κ₀) :
    ∃ d : ℝ, 0 < d ∧ ∀ α : ℝ, 0 < α → ∀ᶠ i in (L:Filter ι),
      let u := critical (κ₀ i) c
      ∀ z : ℂ, ∀ n : ℕ, 0 < n →
        (quad c)^[n] z ∈ closedBall (u*o) (‖u‖*d) →
        Avoid c u z n α →
        ∃ G, Lift c G ((quad c)^[n] z) n (‖u‖*d) ∧ G ((quad c)^[n] z) = z := by
  obtain ⟨K,d₀,X,x,q,_,Y,Z,U⟩ := select_root L s b t e h
  have D := initial_countable L s b (U.mono fun _ v ↦ v.1)
  obtain ⟨W,r,d,C,V,p,g,y,J⟩ := stable domain_open D j Z
  obtain ⟨δ,k,F⟩ := compact_gap C V
  obtain ⟨M,i₀⟩ := C.isBounded.subset_ball 0
  have R : W ⊆ ball 0 (max 1 M) := i₀.trans (ball_subset_ball (le_max_right ..))
  obtain ⟨N,A⟩ := visit_bound b q (le_max_left 1 M) k
  refine ⟨d,y,?_⟩
  intro α a
  obtain ⟨P,_,H⟩ := normalized_lift b a p g N
  filter_upwards [U,F,Y.eventually (closedBall_mem_nhds x y),compact_after s b t e h C V P]
    with i f u m E
  intro u₀ z n n₀ O B₀
  have I := s.no_center (κ₀ i)
  have Q : (quad c)^[n] z / critical (κ₀ i) c ∈ closedBall o d := by
    rw [mem_closedBall]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr I)
    rw [← Continuation.dilate,mul_div_cancel₀ _ I]
    exact mem_closedBall.mp O
  obtain ⟨χ,H₀,V₀,j₀,E₀,G⟩ := J _ Q _ m
  have w : (0:ℂ) ∉ W := fun l ↦ by simpa using k.trans_le (u 0 l).1
  exact H s f.1 (one_pos.trans_le (le_max_left 1 M)) R w H₀ V₀ E₀ E
    (A s f.1 f.2 R u n) B₀ n₀ j₀.symm y G

public theorem no_failures (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η) :
    failures (L:Filter ι) c κ₀ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro o ⟨m,v⟩
  obtain ⟨d,p,H⟩ := over L s b t e h m
  exact v ⟨m,d,p,fun α a ↦ (H α a).mono fun _ z x n n₀ _ ↦ z x n n₀⟩

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
