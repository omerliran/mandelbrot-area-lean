module

public import MandelbrotArea.RimReturnPlaneMotionBox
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
# Normality of the normalized return family on a fixed parameter scale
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

/-- Uniform normality of local return maps on the parameter scale
given by the distance to the earlier centers. No expansion hypothesis
is used for this part. -/
public theorem normal_lag (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ d r M : ℝ, 0 < d ∧ d ≤ 1/2 ∧ 0 < r ∧ 0 < M ∧
      ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ}, InfiniteReturns c →
        Shielded c k B → Revisit c k i j T η ε → 0 < ε → ε ≤ d →
        ∀ a ∈ closedBall c (d*proximity c k), ∀ z ∈ closedBall (1:ℂ) r,
          ‖relativeMap a i j z‖ ≤ M := by
  obtain ⟨d,N,p,F⟩ := target b₀ t e
  obtain ⟨u,K,q,k₀,G⟩ := precritical_distance b₀ t e (N+1)
  obtain ⟨v,v₀,h,H⟩ := parameter_lags b₀ t e (N+1)
  obtain ⟨A,a,Q⟩ := FlightWindow.source b₀
  have P := one_pos.trans_le (Punctures.cost_one k₀ 2)
  have V := Punctures.cost_one (by norm_num : (1:ℝ) ≤ 4) 2
  have W := one_pos.trans_le (Punctures.cost_one V 2)
  have U := one_pos.trans_le V
  have Y := one_pos.trans_le a
  let δ := min (min (v/2) d) (min u (1/A))
  have J : 0 < δ := by unfold δ; positivity
  have L : δ ≤ v/2 := (min_le_left ..).trans (min_le_left ..)
  refine ⟨δ,1/Punctures.cost 2 K/2,_,J,by linarith only [h,L],by positivity,
    mul_pos W U,?_⟩
  intro c k i j ε s y z f g a₁ A₁ x X
  obtain ⟨m,m₀,m₁,w,r₀,r₁⟩ := F s y z f
    (g.trans ((min_le_left ..).trans (min_le_right ..)))
  have S := proximity_pos s.exceptional_mem.2 k
  have B₁ := H s y z (by linarith only [g,L,v₀]) S (gap_clear _ _)
  have C := G s y z (g.trans ((min_le_right ..).trans (min_le_left ..)))
  have E := z.last
  have M : j+m ≤ k+(N+1)*(j-i) := by
    rw [Nat.succ_mul]
    omega
  refine relative_box B₁ (mul_pos v₀ S) k₀ z.first C m₀ M r₀ r₁ ?_ ?_ X
  · have D := (Q s y (norm_nonneg _)).earlier i (z.first.le.trans z.last)
    have O := norm_pos_iff.mpr (s.no_center k)
    have Z := z.gap
    rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ O] at Z
    have i₀ := Z.trans (mul_le_mul_of_nonneg_right
      (g.trans ((min_le_right ..).trans (min_le_right ..))) O.le)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀' Y] at i₀
    have X₀ := dist_triangle (critical j c) (critical i c) 0
    rw [dist_zero_right,dist_zero_right] at X₀
    linarith only [X₀,le_of_mul_le_mul_left (i₀.trans D) Y]
  exact closedBall_subset_closedBall (by
    linarith only [mul_le_mul_of_nonneg_right L S.le]) A₁

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
