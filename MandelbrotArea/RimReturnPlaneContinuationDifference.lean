module

public import MandelbrotArea.RimReturnPlaneContinuationChart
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
# Displacement bounds for excess return times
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
open Reach
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


/-- When two inverse charts almost agree, the excess duration has a branch
nearly fixing the whole target half-disk. Only the longer orbit needs clearance. -/
public theorem difference (v : u ≠ 0) (p : 0 < d) (t : m < n)
    (g : Safe c u o d K A n G) (h : Family H K) (j : Branch c u o d m H)
    (e : 0 < η) (b : η ≤ 1/2) (a : Close G H (η/(64*K))) :
    ∃ f, Lift c f (u*o) (n-m) (‖u‖*d) ∧ Avoid c u (f (u*o)) (n-m) A ∧
      ∀ z ∈ ball o (d/2), dist (f (u*z)/u) z < d*η := by
  let f := (quad c)^[m] ∘ fromChart u o d G
  refine ⟨f,(chart_lift v p (by omega : 0 < n) g.family g.right).suffix t,?_,?_⟩
  · intro i r
    unfold f
    rw [comp_apply,at_center v,← iterate_add_apply]
    exact g.avoids _ (by omega)
  intro z r
  have V : ‖unit o d z‖ ≤ 1/2 := by
    rw [unit_norm _ _ p,div_le_iff₀ p]
    linarith only [mem_ball.mp r]
  obtain ⟨w,l,r₀,D⟩ := meeting h e b V (a _ V)
  have X : f (u*z)/u = Target o d w := by
    unfold f
    rw [comp_apply,at_target v,← D,j _ l,mul_div_cancel_left₀ _ v]
  rw [X]
  have J := stretch_target o w (unit o d z) p
  rw [target_unit _ _ p] at J
  rw [J]
  exact mul_lt_mul_of_pos_left r₀ p

/-- Uniformly small displacements along a varying sequence of excess durations
would give an actual identity germ. -/
public theorem apart_identity (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (h : Lifts (L:Filter ι) c κ₀)
    (p : 0 < d) (a : 0 < A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in (L:Filter ι), let u := critical (κ₀ i) c
      ∀ (n : ℕ) (f : ℂ → ℂ), Lift c f (u*o) n (‖u‖*d) → Avoid c u (f (u*o)) n A →
      ¬∀ z ∈ ball o (d/2), dist (f (u*z)/u) z < ε := by
  by_contra! H
  let P := fun (i : ι) (m : ℕ) (j : ℕ × (ℂ → ℂ)) ↦
    let u := critical (κ₀ i) c
    Lift c j.2 (u*o) j.1 (‖u‖*d) ∧ Avoid c u (j.2 (u*o)) j.1 A ∧
      ∀ z ∈ ball o (d/2), dist (j.2 (u*z)/u) z < resolution m
  have E (m : ℕ) : ∀ᶠ i in (L:Filter ι), ∃ j, P i m j := by
    filter_upwards [H _ (resolution_pos m)] with i w
    dsimp only at w
    push Not at w
    obtain ⟨n,f,g,r,F⟩ := w
    exact ⟨(n,f),g,r,F⟩
  obtain ⟨J,t,y⟩ := diagonal_choice E q (fun i ↦ norm_pos_iff.mpr (s.no_center _))
  obtain ⟨F,k⟩ := select y
  apply no_identity (τ₁:=fun i ↦ (F i).1) L s b v h
  refine ⟨d/2,A,half_pos p,a,fun i ↦ (F i).2,?_,?_⟩
  · filter_upwards [k] with i r
    have U := norm_pos_iff.mpr (s.no_center (κ₀ i))
    exact ⟨recenter r.1 (mul_pos U (half_pos p)) (by
      rw [dist_self,add_zero];exact mul_le_mul_of_nonneg_left (half_le_self p.le) U.le),r.2.1⟩
  intro z l
  apply Metric.tendsto_nhds.mpr
  intro ε w
  filter_upwards [k,(resolution_lim.comp t).eventually (gt_mem_nhds w)] with i u r
  exact (u.2.2 z l).trans r

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
