module

public import MandelbrotArea.RimReturnPlaneReachNecessary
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
# Forward constraints on bad points at a limiting lag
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
namespace Reach

open Duo
variable {σ₀ : ι → ℕ}

public theorem Wall.lag (s : InfiniteReturns c) (h : Wall l c κ₀ S W)
    (m : z ∈ clear l c κ₀) (f : z ∈ frontier W)
    (p : ∀ᶠ i in l, σ₀ i ≤ κ₀ i)
    (u : Tendsto (fun i ↦ Moment.point c (κ₀ i) (ν₀ i)) l (𝓝 x))
    (g : Regular l (fun i ↦ Revisit.lagMap c (κ₀ i) (ν₀ i) (σ₀ i)) G (z-x)) :
    G (z-x)+x ∉ W := by
  intro a
  apply h.avoids z m f
  obtain ⟨ε,b,v⟩ := Metric.isOpen_iff.mp h.opened _ a
  obtain ⟨P,k,Q,d,V⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp g _ (half_pos b))
  obtain ⟨R,e,H⟩ := Metric.mem_nhds_iff.mp d
  refine ⟨closedBall (G (z-x)+x) (ε/2+ε/4),
    (closedBall_subset_ball (by linarith only [b])).trans v,isCompact_closedBall _ _,
    R/2,half_pos e,?_⟩
  filter_upwards [p,k,Metric.tendsto_nhds.mp u _ (lt_min (half_pos e)
    (by positivity : 0 < ε/4))] with i l₀ f₀ y w j
  have n := s.no_center (κ₀ i)
  have t : dist (w/critical (κ₀ i) c) z ≤ R/2 := by
    rw [Plane.shifted n,div_le_iff₀ (norm_pos_iff.mpr n),mul_comm (R/2)]
    exact mem_closedBall.mp j
  have r : Q (w/critical (κ₀ i) c - Moment.point c (κ₀ i) (ν₀ i)) := by
    apply H
    apply mem_ball.mpr
    refine (dist_sub_sub_le _ _ _ _).trans_lt ?_
    linarith only [t,y.trans_le (min_le_left _ _)]
  have A : dist (Revisit.lagMap c (κ₀ i) (ν₀ i) (σ₀ i)
      (w/critical (κ₀ i) c-Moment.point c (κ₀ i) (ν₀ i))) (G (z-x)) < ε/2 := V f₀ r
  rw [Moment.point,← sub_div,Revisit.lag_step s] at A
  refine ⟨σ₀ i-ν₀ i,(Nat.sub_le _ _).trans l₀,
    (quad c)^[σ₀ i-ν₀ i] w/critical (κ₀ i) c,mem_closedBall.mpr ?_,mul_div_cancel₀ _ n⟩
  have a₀ := dist_add_add_le (((quad c)^[σ₀ i-ν₀ i] w-critical (ν₀ i) c)/critical (κ₀ i) c)
    (Moment.point c (κ₀ i) (ν₀ i)) (G (z-x)) x
  simp only [Moment.point,← add_div,sub_add_cancel] at a₀
  exact a₀.trans (add_le_add A.le (y.le.trans (min_le_right _ _)))

public theorem expands (a : AnalyticAt ℂ G 0) (e : G 0 = 0) (h : 1 < ‖deriv G 0‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → ‖z‖ < ‖G z‖ := by
  have u := a.differentiableAt.hasDerivAt.tendsto_slope.norm.eventually (lt_mem_nhds h)
  obtain ⟨r,p,v⟩ := Metric.mem_nhdsWithin_iff.mp u
  refine ⟨r,p,fun z b f ↦ ?_⟩
  have m : 1 < ‖_root_.slope G 0 z‖ := v ⟨mem_ball_zero_iff.mpr f,norm_pos_iff.mp b⟩
  rwa [slope_def_field,e,sub_zero,sub_zero,norm_div,one_lt_div b] at m

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
