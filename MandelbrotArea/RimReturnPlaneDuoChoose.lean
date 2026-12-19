module

public import MandelbrotArea.RimReturnPlaneDuoAnalytic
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
# A single pair of index sequences for the analytic and orbital limits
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

variable {Q : ℕ → ℕ → Prop}

/-- The same two sequences of indices work simultaneously at all accuracies.
Minimize the sum of the visit gap and the distance to the chosen center. -/
public theorem Focused.indices (h : Focused l c κ₀ B T η Q x) :
    ∃ I J : ι → ℕ, Tendsto (fun v ↦ Moment.point c (κ₀ v) (I v)) l (𝓝 x) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l,
        Shielded c (κ₀ v) B ∧ Revisit c (κ₀ v) (I v) (J v) T η ε ∧ Q (κ₀ v) (I v) := by
  let S := fun k : ℕ ↦ ((Finset.range (k+1)) ×ˢ (Finset.range (k+1))).filter
    (fun p ↦ Revisit c k p.1 p.2 T η 1 ∧ Q k p.1)
  let D := fun (k : ℕ) (p : ℕ × ℕ) ↦
    dist (Moment.point c k p.2) (Moment.point c k p.1) + dist (Moment.point c k p.1) x
  have best (k : ℕ) : ∃ p, (S k).Nonempty → p ∈ S k ∧ ∀ v ∈ S k, D k p ≤ D k v := by
    by_cases w : (S k).Nonempty
    · obtain ⟨p,b,f⟩ := Finset.exists_min_image (S k) (D k) w
      exact ⟨p,fun _ ↦ ⟨b,f⟩⟩
    exact ⟨(0,0),fun v ↦ (w v).elim⟩
  choose f F using best
  let I := fun v ↦ (f (κ₀ v)).1
  let J := fun v ↦ (f (κ₀ v)).2
  have U (ε : ℝ) (y : 0 < ε) : ∀ᶠ v in l, dist (Moment.point c (κ₀ v) (I v)) x ≤ ε ∧
      Shielded c (κ₀ v) B ∧ Revisit c (κ₀ v) (I v) (J v) T η ε ∧ Q (κ₀ v) (I v) := by
    filter_upwards [h _ (lt_min one_pos (half_pos y))] with v H
    obtain ⟨a,i,j,g,u,d⟩ := H
    have m : (i,j) ∈ S (κ₀ v) := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (g.first.le.trans g.last)),
        Finset.mem_range.mpr (Nat.lt_succ_of_le g.last)⟩,g.relax (min_le_left _ _),u⟩
    obtain ⟨z,b⟩ := F _ ⟨_,m⟩
    obtain ⟨r,p⟩ := (Finset.mem_filter.mp z).2
    have W : D (κ₀ v) (f (κ₀ v)) ≤ ε := (b _ m).trans (by
      change dist (Moment.point c (κ₀ v) j) (Moment.point c (κ₀ v) i) +
        dist (Moment.point c (κ₀ v) i) x ≤ ε
      linarith only [g.gap,d,min_le_right (1:ℝ) (ε/2)])
    exact ⟨(le_add_of_nonneg_left dist_nonneg).trans W,a,
      ⟨r.first,r.last,r.strong,r.bounded,r.next,
       (le_add_of_nonneg_right dist_nonneg).trans W⟩,p⟩
  exact ⟨I,J,Metric.tendsto_nhds.mpr fun ε p ↦ (U _ (half_pos p)).mono
    fun _ w ↦ w.1.trans_lt (half_lt_self p),fun _ p ↦ (U _ p).mono fun _ w ↦ w.2⟩

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
