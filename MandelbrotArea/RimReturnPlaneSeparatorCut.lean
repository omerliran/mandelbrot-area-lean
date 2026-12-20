module

public import MandelbrotArea.RimReturnPlaneSeparatorUniform
public import MandelbrotArea.SurgeryFlightWindowFrequent
public import MandelbrotArea.RimReturnGapSweepSplit
public import MandelbrotArea.RimReturnExteriorCoverage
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
# A time window at every sufficiently late strong shielded return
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

/-- Two smaller strong visits on the same scale. -/
public structure Cut (c : ℂ) (k i m : ℕ) (T η : ℝ) : Prop where
  size : ‖critical i c‖ ≤ T*‖critical k c‖
  strong : η ≤ ‖dyn c (i+1)‖
  other : ‖critical m c‖ ≤ T*‖critical k c‖
  floor : η ≤ ‖dyn c (m+1)‖
  order : m ≤ i
  time : m+1+i = k

public lemma split_cut (w : Sweep.Split c k m i T δ)
    (q : 0 < δ) (y : η ≤ ‖dyn c (k+1)‖) :
    Cut c k (max m i) (min m i) T (min η (min δ (δ*η))) := by
  have a := w.time
  have b := w.prior
  have L := (mul_le_mul_of_nonneg_left y q.le).trans w.lower
  have h := min_le_right η (min δ (δ*η))
  have p := (h.trans (min_le_left ..)).trans w.strong
  have t := (h.trans (min_le_right ..)).trans L
  rcases le_total m i with e|e
  · rw [max_eq_right e,min_eq_left e]
    exact ⟨w.late,t,w.early,p,e,by omega⟩
  rw [max_eq_left e,min_eq_right e]
  exact ⟨w.early,p,w.late,t,e,by omega⟩

/-- At every sufficiently late strong shielded return, failure
of coverage forces two smaller strong visits and no fixed gain
from the larger of their periods. -/
public theorem cut (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B) (v : 0 < η) :
    ∃ T θ : ℝ, 1 ≤ T ∧ 0 < θ ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k : ℕ in atTop, Shielded c k B → η ≤ ‖dyn c (k+1)‖ →
        ∃ i m, Cut c k i m T θ ∧ proximity c i < (1+δ)*proximity c k := by
  let A := 256*scaleCost*B^2
  obtain ⟨L,p,G⟩ := ExteriorLift.shallow s.exceptional_mem.2 f (le_max_left 1 A)
  obtain ⟨T,d,t,q,J⟩ := Sweep.split b (show 1 ≤ L by linarith only [p])
  let θ := min η (min d (d*η))
  have e : 0 < θ := by unfold θ; positivity
  refine ⟨T,θ,t,e,?_⟩
  intro δ o
  filter_upwards [G,uniform s f o b t e] with k H Y h a
  obtain ⟨j,l,U⟩ := H ((PhaseTube.shielded_slope s.exceptional_mem.2 b h).trans
    (le_max_right ..))
  obtain ⟨m,_,i,C⟩ := J s h l U.le
  have E := split_cut C q a
  have D : Ends c k (max m i) (min m i) B T θ := by
    refine ⟨E.time,h,?_,E.strong,(min_le_left ..).trans a⟩
    rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))]
    exact E.size
  exact ⟨_,_,E,Y _ _ _ D le_rfl E.order D.lt⟩

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
