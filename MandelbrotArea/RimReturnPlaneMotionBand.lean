module

public import MandelbrotArea.RimReturnPlaneMotionRing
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
# An annulus of uniform landing cost about the first visit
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
variable {I₀ J₁ : ι → ℕ}

/-- In a whole annulus centered at the first marked visit one can
land with uniform cost for arbitrarily many fixed additional lags. -/
public theorem ring_landing (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) (p : 0 < R) :
    ∃ r u K : ℝ, 0 < r ∧ r < u ∧ u < R ∧ 0 < K ∧
      ∀ m : ℕ, ∀ᶠ v in (L:Filter ι), ∀ z : ℂ, ‖z‖ ∈ Icc r u →
        ∀ n : ℕ, 0 < n → n ≤ κ₀ v + m*(J₁ v-I₀ v) →
        Landing c (critical (κ₀ v) c) n (Moment.point c (κ₀ v) (I₀ v)+z) K := by
  let X := fun v ↦ Moment.point c (κ₀ v) (I₀ v)
  have Z : closedBall (0:ℂ) T ∈ L.map X :=
    Ultrafilter.mem_map.mpr ((w 1 one_pos).mono fun _ g ↦ mem_closedBall_zero_iff.mpr g.2.bounded)
  obtain ⟨x,_,G⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ Z
  rw [Ultrafilter.coe_map] at G
  have Y : Tendsto X (L:Filter ι) (𝓝 x) := G
  have P : (openTargets (L:Filter ι) c κ₀ (fun v ↦ J₁ v-I₀ v))ᶜ.Countable := by
    apply (initial_countable L s b₀ ((w 1 one_pos).mono fun _ u ↦ u.1)).mono
    apply compl_subset_compl.mpr
    rintro y ⟨d,h,q⟩
    exact keep_hole s b₀ t e w h (q.mono (fun _ u i m ↦ u.2 i (Nat.lt_succ_of_le m)))
  obtain ⟨A,_,F⟩ := many_landings L s b₀ t e w
  obtain ⟨r,u,d,r₀,r₁,u₁,d₀,S,V,B₁,H⟩ := target_ring A P x p
  obtain ⟨K,k,U⟩ := compact_landing s V B₁ (fun _ h ↦ F _ (B₁ h))
  refine ⟨r,u,K,r₀,r₁,u₁,k,?_⟩
  intro m
  filter_upwards [U m,Metric.tendsto_nhds.mp Y _ d₀] with v g h z l
  exact g (X v+z) (H (X v) h.le z l)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
