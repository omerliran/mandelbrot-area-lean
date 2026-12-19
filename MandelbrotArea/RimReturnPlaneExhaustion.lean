module

public import MandelbrotArea.RimReturnPlaneDense
public import MandelbrotArea.SurgeryFlightPressureCoefficients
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
# Normal limits from analytic approximations on larger disks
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
variable {R₀ : ι → ℝ} {Λ : ℝ → ℝ}

@[expose] public def Growth (H : ℂ → ℂ) (Λ : ℝ → ℝ) (R M : ℝ) :=
  ∀ t : ℝ, 1 ≤ t → t ≤ R → ∀ z ∈ ball (0:ℂ) t, ‖H z‖ ≤ Λ t*M

/-- The approximants need only be holomorphic on an exhaustion by disks. -/
public theorem exhaustion (L : Ultrafilter ι)
    (a : ∀ i, AnalyticOnNhd ℂ (Y i) (ball 0 (R₀ i)))
    (g : ∀ i, Growth (Y i) Λ (R₀ i) 1)
    (t : Tendsto R₀ (L:Filter ι) atTop) :
    ∃ H, AnalyticOnNhd ℂ H univ ∧ ∀ z, Regular (L:Filter ι) Y H z := by
  have e : (univ : Set ℂ) ⊆ regularSet (L:Filter ι) Y := by
    intro z _
    let r := ‖z‖+1
    refine ⟨ball 0 r,isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one _)),Λ r*1,?_⟩
    filter_upwards [t.eventually (eventually_ge_atTop r)] with i m
    exact g i r (le_add_of_nonneg_left (norm_nonneg _)) m
  choose H q using fun z ↦ point_limit L (e (mem_univ z))
  have j (r : ℝ) : ∀ᶠ i in (L:Filter ι), AnalyticOnNhd ℂ (Y i) (ball 0 r) := by
    filter_upwards [t.eventually (eventually_ge_atTop r)] with i u
    exact (a i).mono (ball_subset_ball u)
  have w (z : ℂ) : AnalyticAt ℂ H z ∧ Regular (L:Filter ι) Y H z := by
    have m : z ∈ ball (0:ℂ) (‖z‖+1) := mem_ball_zero_iff.mpr (lt_add_one _)
    have v := uniform (j (‖z‖+1)) isOpen_ball ((subset_univ _).trans e) (fun x _ ↦ q x)
    have d := (v.differentiableOn ((j _).mono (fun _ h ↦ h.differentiableOn))
      isOpen_ball).analyticOnNhd isOpen_ball
    exact ⟨d _ m,regular v d isOpen_ball m⟩
  exact ⟨H,fun z _ ↦ (w z).1,fun z ↦ (w z).2⟩

public lemma sampled (p : 0 < ‖z‖) (u : z ∈ clear l c κ₀)
    (r : Tendsto R₀ l atTop) (a : Regular l Y H z)
    (q : ∀ i x, TestedOn c (κ₀ i) (R₀ i) x →
      ‖forms c κ₀ Z₀ i x - Y i x‖ ≤ 1/R₀ i) :
    Regular l (forms c κ₀ Z₀) H z := by
  let l₁ := l ×ˢ 𝓝 z
  have X := tendsto_const_nhds.div_atTop (a:=(1:ℝ)) (r.comp
    (tendsto_fst : Tendsto Prod.fst l₁ l))
  rw [Regular,Metric.tendsto_nhds]
  intro ε d
  filter_upwards [eventual_test p u r tendsto_fst tendsto_snd,
    X.eventually_lt_const (half_pos d),Metric.tendsto_nhds.mp a _ (half_pos d)]
    with j e g h
  have A := q _ _ e
  rw [←dist_eq_norm] at A
  change 1/R₀ j.1 < ε/2 at g
  linarith only [A,g,h,dist_triangle (forms c κ₀ Z₀ j.1 j.2) (Y j.1 j.2) (H z)]

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
