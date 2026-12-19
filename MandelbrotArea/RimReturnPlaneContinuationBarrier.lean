module

public import MandelbrotArea.RimReturnPlaneContinuationLocal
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
# A liftable return system cannot carry a frontier barrier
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


public lemma point_contact (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (p : 0 < d) (a : d ≤ ‖o‖) (r : dist z o < d/128)
    (j : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in (L:Filter ι), ∃ x y : ℂ,
      dist x z ≤ ρ ∧ dist y z ≤ ρ ∧ landing c (critical (κ₀ i) c) d A x y) :
    unit o d z ∈ contacts (L:Filter ι) c κ₀ o d (A/2) := by
  let P := fun (i : ι) (n : ℕ) (v : ℂ × ℂ) ↦ dist v.1 z ≤ resolution n ∧
    dist v.2 z ≤ resolution n ∧ landing c (critical (κ₀ i) c) d A v.1 v.2
  have E (n : ℕ) : ∀ᶠ i in (L:Filter ι), ∃ v, P i n v := by
    filter_upwards [j _ (resolution_pos n)] with i ⟨x,y,t⟩
    exact ⟨(x,y),t⟩
  obtain ⟨J,t,y⟩ := diagonal_choice E q (fun i ↦ norm_pos_iff.mpr (s.no_center _))
  obtain ⟨F,k⟩ := select y
  have T (X : ι → ℂ) (v : ∀ᶠ i in (L:Filter ι), dist (X i) z ≤ resolution (J i)) :
      Tendsto X (L:Filter ι) (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε b
    filter_upwards [v,(resolution_lim.comp t).eventually (gt_mem_nhds b)] with i u m
    exact u.trans_lt m
  exact at_contact L s p a r (T (fun i ↦ (F i).1) (k.mono fun _ r ↦ r.1))
    (T (fun i ↦ (F i).2) (k.mono fun _ r ↦ r.2.1)) (k.mono fun _ r ↦ r.2.2)

open Survivor
variable {σ₀ : ι → ℕ}

/-- The continuum of radii required by a barrier is incompatible with the
finite set of fixed contacts. No information at infinity is required. -/
public theorem no_barrier (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (h : Lifts (L:Filter ι) c κ₀)
    (f : PathBarrier (L:Filter ι) c κ₀ σ₀ α S W) (a : 0 < α) : False := by
  obtain ⟨o,m,g₀⟩ := not_subset.mp (show ¬frontier W ⊆ (places (L:Filter ι) c κ₀)ᶜ from
    fun j ↦ f.toWall.not_thin fun I i t ↦ h.outside L s b v I (i.trans j) t)
  have g := not_not.mp g₀
  obtain ⟨d,p,w,E⟩ := local_landings L s g f a
  obtain ⟨δ,e,Y⟩ := Metric.isOpen_iff.mp domain_open _ g.1
  let O := ball o (min δ (d/128))
  have J : o ∈ O := mem_ball_self (lt_min e (by positivity))
  have H : O ⊆ Reach.clear (L:Filter ι) c κ₀ :=
    (ball_subset_ball (min_le_left _ _)).trans Y
  have M : (O ∩ W).Nonempty := mem_closure_iff_nhds.mp m.1 O (isOpen_ball.mem_nhds J)
  have U : ¬O ⊆ W := by
    rw [f.opened.frontier_eq] at m
    exact fun r ↦ m.2 (r J)
  obtain ⟨x,_,R,t,i,F⟩ := f.thick O H isOpen_ball (convex_ball _ _).isPreconnected M U
  have V := finite (separate L s b v q h p (half_pos (Real.sqrt_pos_of_pos a))
    (by unfold size;positivity)) p w
  apply (Ioo_infinite t).not_finite
  refine (V.image (fun z ↦ dist (Target o d z) x)).subset ?_
  rintro ρ ⟨l,k⟩
  obtain ⟨z,u,j⟩ := F ρ l k
  have y := i (closedBall_subset_closedBall k.le (sphere_subset_closedBall u))
  have z₀ := ball_subset_ball (min_le_right _ _) y
  refine ⟨unit o d z,point_contact L s q p w (mem_ball.mp z₀) (E z z₀ (H y) j),?_⟩
  dsimp only
  rw [target_unit _ _ p]
  exact mem_sphere.mp u

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
