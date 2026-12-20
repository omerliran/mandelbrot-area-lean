module

public import MandelbrotArea.RimReturnPlaneMotionLandCrossing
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
# Controlled landings from instability alone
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
variable {I₀ J₁ : ι → ℕ}

/-- A controlled landing can be obtained in a bounded number of
passes even for a neutral limiting phase derivative. -/
public theorem bounded_landing (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) (h : 0 < θ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in (L:Filter ι),
      ∃ m ≤ N, 0 < m ∧ ∃ z, (quad c)^[m*(J₁ v-I₀ v)] z = 0 ∧
        dist z (critical (I₀ v) c) ≤ θ*‖critical (κ₀ v) c‖ ∧
        ‖deriv ((quad c)^[m*(J₁ v-I₀ v)]) z‖ ≤ C := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b₀
  obtain ⟨ρ,ρ₀,U⟩ := instability b₀ t e
  have p := one_pos.trans_le a
  have P := one_pos.trans_le t
  let D := (1/16)*η/(16*T*A)
  have d₀ : 0 < D := by unfold D; positivity
  obtain ⟨r,u,K,r₀,r₁,u₀,K₀,V⟩ := ring_landing L s b₀ t e w (lt_min ρ₀ (half_pos d₀))
  have Q := u₀.trans_le (min_le_left ..)
  have B₁ := u₀.trans_le (min_le_right ..)
  let M := 1+4*(T+1)/D
  have M₀ : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have M₁ := one_pos.trans_le M₀
  let X := K/(θ/2)
  have X₀ : 0 < X := by unfold X; positivity
  let d := min (min r (θ/2)) ((u-r)/X)
  have d₁ : 0 < d := lt_min (lt_min r₀ (half_pos h)) (div_pos (sub_pos.mpr r₁) X₀)
  have d₂ : d ≤ u := ((min_le_left ..).trans (min_le_left ..)).trans r₁.le
  have d₃ : X*d ≤ u-r := (le_div_iff₀' X₀).mp (min_le_right ..)
  obtain ⟨ε,N,ε₀,H⟩ := U d d₁
  have W : ∀ᶠ v in (L:Filter ι), ∀ m ∈ Iic N,
      dist (sample (I₀ v) (J₁ v) m c) 1 < r/T :=
    (eventually_all_finite (finite_Iic _)).mpr fun m _ ↦
      Metric.tendsto_nhds.mp (sample_limit s b₀ t e w m) _ (div_pos r₀ P)
  refine ⟨N,K*M^N,by positivity,?_⟩
  filter_upwards [w _ (lt_min ε₀ one_pos),V N,W] with v g L₀ S
  let G := lagMap c (κ₀ v) (I₀ v) (J₁ v)
  have J : AnalyticOnNhd ℂ G univ := lag_analytic _ _ _ _
  have Ω := F s g.1 (norm_nonneg _)
  have A₀ (z : ℂ) (o : z ∈ ball (0:ℂ) D) : ‖G z‖ ≤ T+1 :=
    lag_bound Ω t g.2 (min_le_right ..) (mem_ball_zero_iff.mp o)
  have J₁' (z : ℂ) (o : ‖z‖ < u) : ‖deriv G z‖ ≤ M := by
    apply (half_derivative d₀ (J.mono (subset_univ _)) A₀
      (mem_closedBall_zero_iff.mpr (o.trans B₁).le)).trans
    exact le_add_of_nonneg_left one_pos.le
  have I (i : ℕ) (l : i ≤ N) : ‖G^[i] 0‖ ≤ r := by
    unfold G
    rw [lag_power_zero s]
    apply (mul_le_mul_of_nonneg_right g.2.bounded dist_nonneg).trans
    exact (le_div_iff₀' P).mp (S i l).le
  obtain ⟨y,m,l,y₀,Y⟩ := H s g.1 g.2 (lt_min ε₀ one_pos) (min_le_left ..)
  obtain ⟨i,i₀,i₁,z,Z,Z₁,Z₂,Z₃⟩ :=
    first_large J M₀ r₁ J₁' I ⟨m,l,y,y₀,(Q.trans Y).le⟩ d₂ X₀ d₃
  have n₀ := Nat.mul_pos i₀ (Nat.sub_pos_of_lt g.2.first)
  have n₁ := (Nat.mul_le_mul_right (J₁ v-I₀ v) i₁).trans (Nat.le_add_left _ (κ₀ v))
  exact ⟨i,i₁,i₀,land_crossing s h K₀ (Z.le.trans ((min_le_left ..).trans
    (min_le_right ..))) Z₂ Z₃ (L₀ _ Z₁ _ n₀ n₁)⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
