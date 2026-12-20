module

public import MandelbrotArea.RimReturnPlaneMotionLag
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
# Precritical targets of uniformly bounded derivative near expanding visits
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

/-- A precritical point approaches the marked visit at any prescribed
relative accuracy. Its depth is an exact fixed multiple of the lag.
There is a derivative bound independent of the two indices. -/
public theorem tame (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < δ)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (a : ∀ᶠ v in (L:Filter ι),
      1+2*δ ≤ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
    (h : 0 < θ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 < m ∧ 0 < C ∧ ∀ᶠ v in (L:Filter ι),
      ∃ z, (quad c)^[m*(J₁ v-I₀ v)] z = 0 ∧
        dist z (critical (I₀ v) c) ≤ θ*‖critical (κ₀ v) c‖ ∧
        ‖deriv ((quad c)^[m*(J₁ v-I₀ v)]) z‖ ≤ C := by
  obtain ⟨r,M,q,P,H⟩ := stretch_lag b₀ t e p
  obtain ⟨_,D,F⟩ := many_landings L s b₀ t e w
  let X := fun v ↦ Moment.point c (κ₀ v) (I₀ v)
  have Z : closedBall (0:ℂ) T ∈ L.map X :=
    Ultrafilter.mem_map.mpr ((w 1 one_pos).mono fun _ g ↦ mem_closedBall_zero_iff.mpr g.2.bounded)
  obtain ⟨x,_,G⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ Z
  rw [Ultrafilter.coe_map] at G
  have Y : Tendsto X (L:Filter ι) (𝓝 x) := G
  let ρ := r/16
  have R : 0 < ρ := by unfold ρ; positivity
  obtain ⟨o,i,j⟩ := D.exists_dist_lt x (half_pos R)
  obtain ⟨K,A,U⟩ := F o i
  have V := ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 1+δ by linarith only [p])).const_mul_atTop (half_pos h)).eventually
    (eventually_ge_atTop (ρ+K))
  obtain ⟨m,g,m₀⟩ := (V.and (eventually_gt_atTop 0)).exists
  refine ⟨m,K*M^m,m₀,by positivity,?_⟩
  filter_upwards [a,w _ (lt_min R (lt_min (mul_pos p R) (mul_pos p (half_pos h)))),U m,
    Y.eventually (ball_mem_nhds _ (half_pos R))] with v a₀ b f y
  have q₀ := b.2.first
  have m₁ := f (m*(J₁ v-I₀ v)) (Nat.mul_pos m₀ (Nat.sub_pos_of_lt q₀)) (Nat.le_add_left _ _)
  have T₀ : dist o (X v) ≤ ρ := by
    linarith only [dist_triangle o x (X v),dist_comm x o,j,dist_comm x (X v),mem_ball.mp y]
  have W := land_fixed s b.2 (H s b.1 b.2 a₀) R (by unfold ρ; linarith) (half_pos h)
    T₀ (min_le_left ..) ((min_le_right ..).trans (min_le_left ..))
    ((min_le_right ..).trans (min_le_right ..)) m₁ A g
  rwa [show 2*(θ/2) = θ by ring] at W

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
