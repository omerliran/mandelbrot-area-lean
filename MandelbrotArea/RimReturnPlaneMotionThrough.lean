module

public import MandelbrotArea.RimReturnPlaneMotionPair
public import MandelbrotArea.RimReturnPlaneMotionLimit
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
# Parameter rigidity from backward orbits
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
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}

open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

/-- No expansion margin is required if two close positions can
be reached from moving targets on a common disk. -/
public theorem approach_flat (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < d) (o : d ≤ 1) (u : Approach (L:Filter ι) c κ₀ I₀ J₁ d) :
    TendstoLocallyUniformlyOn (fun v ↦ relativeVisit c (κ₀ v) (I₀ v) (J₁ v))
      (fun _ ↦ 1) (L:Filter ι) (ball 0 1) := by
  obtain ⟨G,g,v⟩ := relative_limit L s b₀ t (w _ one_pos)
  obtain ⟨a,r,M,h,k,R,M₁,H⟩ := sample_family b₀ t e
  have P : 0 < M := by linarith only [M₁]
  apply v.congr_right
  apply g.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos)
  filter_upwards [ball_mem_nhds (0:ℂ) (lt_min h (show 0 < d/8 by positivity))] with x X
  obtain ⟨y,z⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp X)
  apply tendsto_nhds_unique (v.tendsto_at (mem_ball_zero_iff.mpr
    (y.trans (by linarith only [k]))))
  apply Metric.tendsto_nhds.mpr
  intro ε q
  have W : 0 < 2*M/r + 1 := by positivity
  obtain ⟨θ,b,c₀⟩ := exists_between (lt_min R (div_pos q W))
  obtain ⟨r₀,u₀⟩ := lt_min_iff.mp c₀
  have U := (lt_div_iff₀ W).mp u₀
  filter_upwards [w a h,close_pair s f b₀ t e w p o u b] with i J F
  have S := proximity_pos s.exceptional_mem.2 (κ₀ i)
  let α := atScale c (κ₀ i) x
  have A₀ : α ∈ ball c (a*proximity c (κ₀ i)) := by
    unfold α
    rw [mem_ball,scale_distance s,mul_comm]
    exact mul_lt_mul_of_pos_right y S
  have A₁ : α ∈ closedBall c (d*proximity c (κ₀ i)/8) := by
    unfold α
    rw [mem_closedBall,scale_distance s,mul_comm,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right z.le S.le
  obtain ⟨Y,B₁,B₂⟩ := F _ A₁
  have E := H s J.1 J.2 h le_rfl
  have V := scaled_change R (E.slices _ A₀) (E.bound _ A₀) (mem_ball.mpr (B₁.trans_lt r₀))
  change dist (critical (J₁ i) α / critical (I₀ i) α) 1 < ε
  rw [← relative_at_one J.2.first.le]
  apply lt_of_le_of_lt (dist_triangle _ (relativeMap α (I₀ i) (J₁ i) Y) _)
  rw [dist_comm _ (relativeMap _ _ _ Y)]
  apply lt_of_le_of_lt (add_le_add V B₂)
  apply lt_of_le_of_lt _ U
  rw [mul_add,mul_one,mul_comm θ]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  gcongr

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
