module

public import MandelbrotArea.RimReturnPlaneCircles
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
# Zero extension of analytic functions of the target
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
public lemma Flow.isolated (p : Flow U f H a) (y : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ closedBall y r, z ≠ y → H z ≠ 0 := by
  rcases (p.entire _ (mem_univ y)).eventually_eq_zero_or_eventually_ne_zero with j|j
  · exact (p.nonzero (funext fun z ↦ p.entire.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ y) j (mem_univ z))).elim
  obtain ⟨r,t,w⟩ := Metric.mem_nhdsWithin_iff.mp j
  exact ⟨r/2,half_pos t,fun _ m d ↦ w ⟨closedBall_subset_ball (half_lt_self t) m,d⟩⟩

public theorem Flow.suppress (p : Flow U f H a) (u : Fills U)
    (n : x ∉ U) (h : H x ≠ 0)
    (j : ∀ᶠ z in 𝓝 x, z ∈ U → AnalyticAt ℂ φ (f z))
    (k : ∀ y ∉ U, H y ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in 𝓝 y, z ∈ U → ‖φ (f z)‖ < ε) :
    ∀ᶠ z in 𝓝 x, z ∈ U → φ (f z) = 0 := by
  let F := U.indicator (φ ∘ f)
  have E (z : ℂ) (q : z ∈ U) : F z = φ (f z) := indicator_of_mem q _
  have L (z : ℂ) (q : z ∉ U) : F z = 0 := indicator_of_notMem q _
  obtain ⟨R,t,m⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (j.and ((p.entire x (mem_univ _)).continuousAt.eventually_ne h))
  have w : 0 < R/5 := by positivity
  have M (z : ℂ) (b : z ∈ closedBall x (5*(R/5))) :
      (z ∈ U → AnalyticAt ℂ φ (f z)) ∧ H z ≠ 0 :=
    m (by rwa [show 5*(R/5) = R by ring] at b)
  have A (z : ℂ) (b : z ∈ closedBall x (5*(R/5))) (c : z ∈ U) : AnalyticAt ℂ F z := by
    apply (((M z b).1 c).comp (p.hol z c)).congr
    filter_upwards [p.op.mem_nhds c] with v d
    exact (E _ d).symm
  have C : ContinuousOn F (closedBall x (5*(R/5))) := by
    intro y b
    apply ContinuousAt.continuousWithinAt
    by_cases s : y ∈ U
    · exact (A y b s).continuousAt
    rw [ContinuousAt,L y s,Metric.tendsto_nhds]
    intro ε d
    filter_upwards [k y s (M y b).2 ε d] with z l
    rw [dist_zero_right]
    by_cases q : z ∈ U
    · rw [E z q]
      exact l q
    · rwa [L z q,norm_zero]
  filter_upwards [ball_mem_nhds x w] with z b i
  rw [← E z i]
  refine Barrier.zeros w (fun y l e ↦ A y l (Classical.byContradiction fun g ↦ e (L y g))) C ?_
    (mem_ball.mp b).le
  intro r g _
  obtain ⟨y,d,q⟩ := u.missing n g
  exact ⟨y,mem_sphere.mp d,L _ q⟩

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
