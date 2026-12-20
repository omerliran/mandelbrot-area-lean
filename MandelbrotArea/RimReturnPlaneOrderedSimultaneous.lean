module

public import MandelbrotArea.RimReturnPlaneOrderedNearby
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
# Arbitrarily many bounded derivatives near every point of a connected set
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
open Duo Continuation

/-- Every point of the compact obstruction is witnessed at once with a
common positive clearance depending only on the observation scale. -/
public theorem simultaneous (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (g : S ⊆ failures (L:Filter ι) c κ₀) (k : IsCompact S) (p : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∀ N : ℕ, ∀ᶠ i in (L:Filter ι),
      ∀ x ∈ S, many c (critical (κ₀ i) c) x R α N := by
  let P := fun E : Set ℂ ↦ ∃ α : ℝ, 0 < α ∧ ∀ N : ℕ, ∀ᶠ i in (L:Filter ι),
    ∀ x ∈ E, many c (critical (κ₀ i) c) x R α N
  apply k.induction_on (p:=P)
  · exact ⟨1,one_pos,fun _ ↦ Eventually.of_forall fun _ _ j ↦ j.elim⟩
  · rintro E F a ⟨α,u,v⟩
    exact ⟨α,u,fun y ↦ (v y).mono fun _ H _ m ↦ H _ (a m)⟩
  · rintro E F ⟨α,u,v⟩ ⟨A,j,H⟩
    refine ⟨min α A,lt_min u j,?_⟩
    intro N
    filter_upwards [v N,H N] with i a d x m
    rcases m with l|l
    · exact (a x l).move (s.no_center _) (by rw [dist_self,add_zero]) (min_le_left _ _)
    exact (d x l).move (s.no_center _) (by rw [dist_self,add_zero]) (min_le_right _ _)
  intro x m
  exact ⟨ball x (R/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos p)),
    nearby L s b t e h (g m) p⟩

/-- A necessary alternative applying at every scale around the entire
continuum. The clearance is independent of the number of visits. -/
public theorem continuum_trails {u₀ : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i)) :
    ∃ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S ∧ IsConnected S ∧ S.Nontrivial ∧
      ∀ d : ℝ, 0 < d → ∃ α : ℝ, 0 < α ∧ ∀ N : ℕ, ∀ᶠ i in (L:Filter ι),
        ∀ x ∈ S, many c (critical (κ₀ i) c) x d α N := by
  obtain ⟨S,j,k,f,n⟩ := continuum L s h b t e p w
  obtain ⟨θ,y,a⟩ := interior_fine L s b t e w
  exact ⟨S,j.trans sdiff_subset,k,f,n,fun _ r ↦
    simultaneous L s b (by linarith : 1 ≤ T+1) y a j k r⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
