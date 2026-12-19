module

public import MandelbrotArea.RimReturnPlaneFilled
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
# Joint convergence on the open component of local bounds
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
public lemma uniform [l.NeBot] (h : ∀ᶠ i in l, AnalyticOnNhd ℂ (Y i) S) (o : IsOpen S)
    (g : S ⊆ regularSet l Y) (t : ∀ z ∈ S, Tendsto (fun i ↦ Y i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn Y f l S := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε p x v
  obtain ⟨D,b,K,A⟩ := g v
  obtain ⟨r,a,c⟩ := Metric.mem_nhds_iff.mp (inter_mem b (o.mem_nhds v))
  have q : 0 < ε/4 := by positivity
  have m : ∀ᶠ y in 𝓝 x, 2*K/r * dist y x < ε/4 :=
    (continuous_const.mul (continuous_id'.dist continuous_const)).continuousAt
      (gt_mem_nhds (by simpa using q : 2*K/r * dist x x < ε/4))
  refine ⟨ball x r ∩ {y | 2*K/r*dist y x < ε/4},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ a) m),?_⟩
  have j := t x v
  filter_upwards [Metric.tendsto_nhds.mp j _ q,A,h] with i e u H
  intro y d
  have w (i) (g₀ : AnalyticOnNhd ℂ (Y i) S) (b : ∀ z ∈ D, ‖Y i z‖ ≤ K) : dist (Y i y) (Y i x) ≤ ε/4 := by
    have v₁ : MapsTo (Y i) (ball x r) (closedBall (Y i x) (2*K)) := by
      intro z m
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        linarith only [b z (c m).1,b x (c (mem_ball_self a)).1])
    exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (g₀.mono (c.trans inter_subset_right)).differentiableOn v₁ d.1).trans (le_of_lt d.2)
  have L : dist (f y) (f x) ≤ ε/4 := le_of_tendsto
    ((t y (c d.1).2).dist j) ((h.and A).mono fun i j ↦ w i j.1 j.2)
  linarith only [dist_triangle (f y) (f x) (Y i y),dist_triangle (f x) (Y i x) (Y i y),
    dist_comm (f x) (Y i x),dist_comm (Y i x) (Y i y),w i H u,e,L,p]

public theorem sheet_limit (L : Ultrafilter ι) (h : ∀ i, AnalyticOnNhd ℂ (Y i) univ) :
    ∃ f, AnalyticOnNhd ℂ f (sheet (L:Filter ι) Y) ∧
      ∀ z ∈ sheet (L:Filter ι) Y, Regular (L:Filter ι) Y f z ∧
        Regular (L:Filter ι) (deriv ∘ Y) (deriv f) z := by
  have m (z : ℂ) : ∃ y, z ∈ sheet (L:Filter ι) Y → Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 y) := by
    by_cases e : z ∈ sheet (L:Filter ι) Y
    · obtain ⟨y,j⟩ := point_limit L (sheet_sub e)
      exact ⟨y,fun _ ↦ j⟩
    exact ⟨0,fun j ↦ (e j).elim⟩
  choose f t using m
  have v := uniform (Eventually.of_forall fun i ↦ (h i).mono (subset_univ _)) sheet_open sheet_sub t
  have a := Eventually.of_forall (f:=(L:Filter ι))
    fun i ↦ (h i).differentiableOn.mono (subset_univ (sheet (L:Filter ι) Y))
  have e := (v.differentiableOn a sheet_open).analyticOnNhd sheet_open
  have d := v.deriv a sheet_open
  exact ⟨f,e,fun _ m ↦ ⟨regular v e sheet_open m,regular d e.deriv sheet_open m⟩⟩

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
