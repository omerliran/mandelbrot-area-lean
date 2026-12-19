module

public import MandelbrotArea.RimReturnPlaneContinuationDifference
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
# Separation at arbitrary durations with a common clearance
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


@[expose] public def apart (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (o : ℂ) (d K A : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l, let u := critical (κ₀ i) c
    ∀ {n m : ℕ} {G H : ℂ → ℂ}, Safe c u o d K A n G → Safe c u o d K A m H →
      Close G H ε → n = m ∧ EqOn G H (closedBall 0 (1/2))

public theorem separate (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (h : Lifts (L:Filter ι) c κ₀)
    (p : 0 < d) (a : 0 < A) (r : 0 < K) : apart (L:Filter ι) c κ₀ o d K A := by
  obtain ⟨ε,y,j⟩ := apart_identity (o:=o) L s b v q h p a
  let η := min (ε/d) (1/2)
  have t : 0 < η := by unfold η; positivity
  have i : η ≤ 1/2 := min_le_right _ _
  have W : d*η ≤ ε := by
    rw [mul_comm,← le_div_iff₀ p]
    exact min_le_left _ _
  refine ⟨η/(64*K),by positivity,?_⟩
  filter_upwards [j] with l F
  let u := critical (κ₀ l) c
  have U : u ≠ 0 := s.no_center _
  have T {n m : ℕ} {G H : ℂ → ℂ} (g : Safe c u o d K A n G)
      (f : Safe c u o d K A m H) (c₁ : Close G H (η/(64*K))) : n ≤ m := by
    by_contra! r
    obtain ⟨φ,L₀,C,D⟩ := difference U p r g f.family f.right t i c₁
    exact F _ _ L₀ C (fun z w ↦ (D z w).trans_le W)
  intro _ n m G H g f c₁
  have Z := (T g f c₁).antisymm (T f g c₁.symm)
  subst m
  exact ⟨rfl,coincidence U p g.family g.right f.right t i c₁.symm⟩

/-- Limits of positive-duration charts having common clearance. -/
@[expose] public def limitChart (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ)
    (o : ℂ) (d K A : ℝ) (G : ℂ → ℂ) :=
  Family G K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ n : ℕ, 0 < n ∧
    ∃ H : ℂ → ℂ, Safe c (critical (κ₀ i) c) o d K A n H ∧ Close G H ε

public lemma apart_limits [l.NeBot] (s : apart l c κ₀ o d K A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G H : ℂ → ℂ}, limitChart l c κ₀ o d K A G →
      limitChart l c κ₀ o d K A H → Close G H ε → EqOn G H (closedBall 0 (1/2)) := by
  obtain ⟨ε,y,h⟩ := s
  refine ⟨ε/2,half_pos y,?_⟩
  intro G H g a j z t
  by_contra n₀
  have E := dist_pos.mpr n₀
  let η := min (ε/4) (dist (G z) (H z)/4)
  have i : 0 < η := by unfold η; positivity
  obtain ⟨_,A₀,⟨_,_,U,u₁,u₂⟩,_,_,V,v₁,v₂⟩ :=
    (h.and ((g.2 η i).and (a.2 η i))).exists
  have c₀ := (u₂.symm.trans (j.trans v₂)).increase
    (show η + (ε/2+η) ≤ ε by linarith only [show η ≤ ε/4 from min_le_left _ _])
  have R := (A₀ u₁ v₁ c₀).2 t
  have D := u₂ z (mem_closedBall_zero_iff.mp t)
  rw [R] at D
  linarith only [show η ≤ dist (G z) (H z)/4 from min_le_right _ _,D,E,
    v₂ z (mem_closedBall_zero_iff.mp t),dist_triangle_right (G z) (H z) (V z)]

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
