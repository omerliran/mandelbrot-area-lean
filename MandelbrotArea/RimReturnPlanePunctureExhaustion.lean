module

public import MandelbrotArea.RimReturnPlanePunctureWindow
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
# Holomorphic limits off a moving set of posts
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
variable {R₀ : ι → ℝ} {Λ : ℝ → ℝ}

public theorem exhaustion (L : Ultrafilter ι)
    (a : ∀ i, AnalyticOnNhd ℂ (Y i) (window c (κ₀ i) (ν₀ i) (R₀ i)))
    (g : ∀ i, growth c (κ₀ i) (ν₀ i) (Y i) Λ (R₀ i) 1)
    (t : Tendsto R₀ (L:Filter ι) atTop) :
    ∃ H, AnalyticOnNhd ℂ H (domain (L:Filter ι) c κ₀ ν₀) ∧
      ∀ z ∈ domain (L:Filter ι) c κ₀ ν₀, Regular (L:Filter ι) Y H z := by
  let D := domain (L:Filter ι) c κ₀ ν₀
  have s := regular_on g t
  have m (z : ℂ) : ∃ v, z ∈ D → Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 v) := by
    by_cases e : z ∈ D
    · obtain ⟨y,j⟩ := point_limit L (s e)
      exact ⟨y,fun _ ↦ j⟩
    exact ⟨0,fun j ↦ (e j).elim⟩
  choose H q using m
  have w (z : ℂ) (u : z ∈ D) : AnalyticAt ℂ H z ∧ Regular (L:Filter ι) Y H z := by
    obtain ⟨r,d,p,b,A⟩ := eventually_inside u
    let E := ball z d ∩ D
    have o : IsOpen E := isOpen_ball.inter domain_open
    have l : z ∈ E := ⟨mem_ball_self b,u⟩
    have j : ∀ᶠ i in (L:Filter ι), AnalyticOnNhd ℂ (Y i) E := by
      filter_upwards [A,t.eventually (eventually_ge_atTop r)] with i v h
      exact (a i).mono ((inter_subset_left.trans v).trans (larger (one_pos.trans_le p) h))
    have v := uniform j o (inter_subset_right.trans s) (fun x m ↦ q x m.2)
    have e := (v.differentiableOn (j.mono (fun _ h ↦ h.differentiableOn)) o).analyticOnNhd o
    exact ⟨e _ l,regular v e o l⟩
  exact ⟨H,fun z u ↦ (w z u).1,fun z u ↦ (w z u).2⟩

public theorem zero (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (k : 1 ≤ K) (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (m : ∀ i, Marker c (κ₀ i) (ν₀ i) (Y i) (P₀ i) (V₁ i) K)
    (h : AnalyticOnNhd ℂ H (domain (L:Filter ι) c κ₀ ν₀))
    (q : ∀ x ∈ clear (L:Filter ι) c κ₀, 0 < ‖x‖ →
      Regular (L:Filter ι) (forms c κ₀ Z₀) H x) :
    EqOn H 0 (domain (L:Filter ι) c κ₀ ν₀) := by
  obtain ⟨G,p,v,j⟩ := passage L m
  obtain ⟨U,_,_,o,u,Q⟩ := clear_domain s b L T.shield
  apply dense_zero s b k T j domain_open
    (domain_count L s b T.shield (fun i ↦ (m i).time)) h (marked s T.shield j) o u
  intro x e
  exact q x (Q _ (.inr e)).2 (Q _ (.inr e)).1

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
