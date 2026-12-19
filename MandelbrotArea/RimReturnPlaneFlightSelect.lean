module

public import MandelbrotArea.RimReturnPlaneFlightOmit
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
# Selecting enough resolutions along one ultrafilter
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
open Sweep.LimitPosts
variable {S₀ : ℝ → ℕ → Prop} {Q : ℕ → Prop}

public lemma GapAt.grow (p : 0 < t) (e : t ≤ d) (g : GapAt c k t ε) :
    GapAt c k d ε := by
  intro x r y h
  obtain ⟨a,l,j⟩ := g _ _ y (h.trans (one_div_le_one_div_of_le p e))
  exact ⟨a,⟨l.1,l.2.trans (add_le_add le_rfl e)⟩,j⟩

/-- No lower bound on the decay of the gap sizes is required. -/
public theorem select (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : Omits (L:Filter ι) c κ₀) :
    ∃ S₀ : ℝ → ℕ → Prop, Via c 1 S₀ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (L:Filter ι), S₀ ε (κ₀ i) := by
  choose f p G using fun n ↦ eventual_gap L h (resolution_pos n)
  let Q := fun ε k ↦ ∀ n, ε ≤ resolution n → GapAt c k (resolution n) (f n)
  have V {v w : ℝ} {k : ℕ} (a : v ≤ w) (g : Q v k) : Q w k :=
    fun n u ↦ g n (a.trans u)
  have W (t : ℝ) (m : 0 < t) : ∃ n, resolution n < t :=
    (resolution_lim.eventually (gt_mem_nhds m)).exists
  choose n w using W
  let Δ := fun t ↦ if j : 0 < t then f (n t j) else 1
  have a (t : ℝ) (u : 0 < t) (_ : t ≤ 1) : 0 < Δ t := by
    rw [show Δ t = _ from dite_eq_left u]
    exact p _
  have e : EventuallyGaps c Q Δ := by
    intro t i _
    rw [show Δ t = _ from dite_eq_left i]
    exact ⟨_,resolution_pos (n t i),fun k y ↦
      (y _ le_rfl).grow (resolution_pos _) (w t i).le⟩
  refine ⟨Q,via (S₀:=Q) s a V e 1,?_⟩
  intro ε z
  obtain ⟨N,q⟩ := eventually_atTop.mp (resolution_lim.eventually (gt_mem_nhds z))
  have H : ∀ᶠ i in (L:Filter ι), ∀ n ∈ Finset.range N,
      GapAt c (κ₀ i) (resolution n) (f n) :=
    (Finset.eventually_all _).mpr fun n _ ↦ G n
  filter_upwards [H] with i j
  intro m y
  exact j m (Finset.mem_range.mpr (lt_of_not_ge fun g ↦ (q m g).not_ge y))

public theorem omits_coverage (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < R) (h : Omits (L:Filter ι) c κ₀)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i)) : Ample c := by
  obtain ⟨Q,g,H⟩ := select L s h
  apply trial_coverage s b t p g.access (N:=N)
  intro ε v
  obtain ⟨i,a,j⟩ := ((w _ v).and_eventually (H _ v)).exists
  exact ⟨κ₀ i,j,a⟩

public theorem length_coverage (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < R) (h : ∀ i, Shielded c (κ₀ i) B)
    (g : μH[1] (deepLimit (L:Filter ι) c κ₀) = 0)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i)) : Ample c :=
  omits_coverage L s b t p (of_null L s b h g) w

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
