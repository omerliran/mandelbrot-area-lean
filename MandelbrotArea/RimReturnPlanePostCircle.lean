module

public import MandelbrotArea.RimReturnPlaneReturnDisk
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
# Circles separated from all earlier normalized critical values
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
public lemma shifted (v : u ≠ 0) :
    dist (x/u) y = dist x (u*y)/‖u‖ := by
  rw [← scale_dist u, mul_div_cancel_left₀ _ v]

public theorem post_circle (L : Ultrafilter ι) (y : ℂ) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) (p : 0 < R) :
    ∃ r ∈ Icc R (2*R), ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in (L:Filter ι),
      ∀ z ∈ sphere y r, ∀ j ≤ κ₀ i, ε ≤ dist (critical j c/critical (κ₀ i) c) z := by
  obtain ⟨δ,d,k⟩ := Sweep.hole b (le_max_left 1 ‖y‖) p
  have E (i : ι) : ∃ r ∈ Icc R (2*R),
      ∀ j ≤ κ₀ i, δ < |dist (critical j c/critical (κ₀ i) c) y-r| := by
    let u := critical (κ₀ i) c
    have v : u ≠ 0 := s.no_center _
    have t := norm_pos_iff.mpr v
    obtain ⟨r,e,A⟩ := k (x:=u*y) s (h i) (by
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) t.le)
    refine ⟨r/‖u‖,⟨(le_div_iff₀ t).mpr e.1,(div_le_iff₀ t).mpr e.2⟩,?_⟩
    intro j l
    rw [shifted v,← sub_div,abs_div,abs_of_pos t,lt_div_iff₀ t]
    exact A j l
  choose r t A using E
  have J : Icc R (2*R) ∈ L.map r := Ultrafilter.mem_map.mpr (Eventually.of_forall t)
  obtain ⟨a,v,m⟩ := isCompact_Icc.ultrafilter_le_nhds' _ J
  rw [Ultrafilter.coe_map] at m
  have e : Tendsto r (L:Filter ι) (𝓝 a) := m
  refine ⟨a,v,δ/2,half_pos d,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp e _ (half_pos d)] with i k z g j l
  have D := A i j l
  have Z := mem_sphere.mp g
  let w := critical j c/critical (κ₀ i) c
  rw [Real.dist_eq,abs_lt] at k
  rcases lt_abs.mp D with r|r
  · linarith only [r,k.1,Z,dist_triangle w z y]
  · linarith only [r,k.2,Z,dist_triangle z w y,dist_comm z w]

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
