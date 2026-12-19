module

public import MandelbrotArea.RimReturnPlaneFlightBlocked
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
# Countability of blocked positions off the limiting critical orbit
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
/-- At each fixed resolution there are only finitely many contacts in a bounded
annulus. Taking the union covers all obstructions off the limiting orbit. -/
public theorem blocked_countable (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (t : IsTotallyDisconnected (postLimit (L:Filter ι) c κ₀)) (U₁ : ι → Set ℂ) :
    ({z | Blocked (L:Filter ι) c κ₀ U₁ z} \ postLimit (L:Filter ι) c κ₀).Countable := by
  obtain ⟨eligible,E,h⟩ := separate_outside L s t
  let V := fun δ ↦ closedBall (0:ℂ) (1/δ) ∩ {z : ℂ | δ/8 ≤ ‖z‖}
  let C := fun n ↦ {z ∈ V (resolution n) |
    contact (L:Filter ι) c κ₀ (fun _ _ ↦ True) (resolution n/8) z}
  have finite (n : ℕ) : (C n).Finite := by
    have p : 0 < resolution n/8 := div_pos (resolution_pos n) (by norm_num)
    exact finite_contacts L s E (h _ p) p
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
      (fun z m ↦ m.2)
  apply ((Set.countable_iUnion (fun n ↦ (finite n).countable)).insert 0).mono
  rintro z ⟨a,b⟩
  rcases eq_or_ne z 0 with j|j
  · exact Or.inl j
  right
  obtain ⟨δ,p,G⟩ := clear_compact L (isCompact_singleton (x:=z)) (singleton_subset_iff.mpr b)
  have e := norm_pos_iff.mpr j
  obtain ⟨n,w⟩ := (resolution_lim.eventually (ge_mem_nhds
    (lt_min p (lt_min e (one_div_pos.mpr e))))).exists
  have u := resolution_pos n
  obtain ⟨w₁,w₂,w₃⟩ := (show resolution n ≤ δ ∧ resolution n ≤ ‖z‖ ∧
      resolution n ≤ 1/‖z‖ by simpa only [le_min_iff] using w)
  have r : ‖z‖ ≤ 1/resolution n := (le_one_div e u).mpr w₃
  refine mem_iUnion.mpr ⟨n,⟨mem_closedBall_zero_iff.mpr r,?_⟩,blocked_contact L s q a u ?_⟩
  · change resolution n/8 ≤ ‖z‖
    linarith only [u,w₂]
  filter_upwards [G] with i g
  exact ⟨w₂,r,fun _ _ j _ ↦ w₁.trans (g z rfl j)⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
