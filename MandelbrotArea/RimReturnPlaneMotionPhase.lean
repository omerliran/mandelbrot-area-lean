module

public import MandelbrotArea.RimReturnPlaneMotionGeneral
public import MandelbrotArea.RimReturnPlaneDuoSlope
public import MandelbrotArea.RimReturnPlaneMotionPair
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
# Uniform upper and lower slopes in one phase disk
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

public lemma phase_origin (s : InfiniteReturns c) (Ω : Source c k r R A B δ)
    (t : 1 ≤ T) (h : Revisit c k i j T η ε) (v : ε ≤ (1/2)^2*η/(8*T*A)) :
    1/8 ≤ ‖deriv (lagMap c k i j) 0‖ := by
  have H := monotone Ω t h.first.le h.last h.bounded h.strong
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (h.gap.trans v)
  have D := congrArg norm (dyn_add c i (j-i))
  rw [Nat.sub_add_cancel h.first.le,norm_mul] at D
  rw [D] at H
  have W := lag_power_deriv s k i j 1 0
  rw [iterate_one,one_mul,mul_zero,add_zero] at W
  rw [W]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short_of_out s.exceptional_mem.2 i).nonzero)
  rw [show (1:ℝ)/8 = (1-1/2)^3 by norm_num]
  exact H

/-- Uniform control of a single lag in phase coordinates. -/
public structure LocalStep (c : ℂ) (i q : ℕ) (r R M ε : ℝ) : Prop where
  move : ∀ z : ℂ, dist z (critical i c) ≤ R*r →
    dist ((quad c)^[q] z) (critical i c) ≤ M*dist z (critical i c) + ε*r
  lower : ∀ z : ℂ, dist z (critical i c) ≤ R*r → 1/16 ≤ ‖mulAt c z q‖
  upper : ∀ z : ℂ, dist z (critical i c) ≤ R*r → ‖mulAt c z q‖ ≤ M

public lemma phase_step_bounds (s : InfiniteReturns c) (h : Revisit c k i j T η ε)
    (p : 0 < d) (q : 0 < T)
    (H : ∀ x ∈ ball (0:ℂ) d, ‖lagMap c k i j x‖ ≤ T+1)
    (E : 1/8 ≤ ‖deriv (lagMap c k i j) 0‖)
    (y : R < d/2) (a : 16*(T+1)/d*(R/d) ≤ 1/16) :
    LocalStep c i (j-i) ‖critical k c‖ R (4*(T+1)/d+1) ε := by
  let F := lagMap c k i j
  have J := (lag_analytic c k i j).mono (subset_univ (ball 0 d))
  have W := s.no_center k
  have P := norm_pos_iff.mpr W
  have A (z : ℂ) (g : dist z (critical i c) ≤ R*‖critical k c‖) :
      dist ((quad c)^[j-i] z) (critical i c) ≤
        (4*(T+1)/d+1)*dist z (critical i c) + ε*‖critical k c‖ ∧
      1/16 ≤ ‖mulAt c z (j-i)‖ ∧ ‖mulAt c z (j-i)‖ ≤ 4*(T+1)/d+1 := by
    let x := (z-critical i c)/critical k c
    have B : ‖x‖ = dist z (critical i c)/‖critical k c‖ := by rw [dist_eq_norm]; exact norm_div ..
    have V : ‖x‖ ≤ R := by rwa [B,div_le_iff₀ P]
    have U : x ∈ ball (0:ℂ) (d/2) := mem_ball_zero_iff.mpr (V.trans_lt y)
    have X : critical i c+critical k c*x=z := by
      unfold x
      rw [mul_div_cancel₀ _ W,add_sub_cancel]
    have S := lag_power_deriv s k i j 1 x
    rw [iterate_one,one_mul,X,(state c z _).2.deriv] at S
    constructor
    · have O := scaled_change p J H (ball_subset_ball (half_lt_self p).le U)
      have G := (norm_le_norm_sub_add (F x) (F 0))
      unfold F at G
      rw [← dist_eq_norm,lag_zero h.first.le] at G
      have L := G.trans (add_le_add O h.gap)
      rw [lagMap,X,norm_div,← dist_eq_norm,div_le_iff₀ P,dist_zero_right,B,
        add_mul] at L
      apply L.trans
      apply add_le_add_left
      have Z := dist_nonneg (x:=z) (y:=critical i c)
      rw [show 2*(T+1)*(dist z (critical i c)/‖critical k c‖/d)*‖critical k c‖ =
          2*(T+1)/d * dist z (critical i c) by field_simp]
      exact mul_le_mul_of_nonneg_right (by
        rw [show 4*(T+1)/d=2*(2*(T+1)/d) by ring]
        linarith only [div_pos (by linarith : 0 < 2*(T+1)) p]) Z
    rw [show mulAt c z (j-i) = deriv (lagMap c k i j) x from S.symm]
    constructor
    · have Y := scaled_slope p J H U
      rw [dist_zero_right] at Y
      have D := Y.trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right V p.le) (by positivity)).trans a)
      linarith only [D,E,norm_sub_norm_le (deriv (lagMap c k i j) 0) (deriv (lagMap c k i j) x),
        dist_eq_norm (deriv (lagMap c k i j) x) (deriv (lagMap c k i j) 0),
        norm_sub_rev (deriv (lagMap c k i j) x) (deriv (lagMap c k i j) 0)]
    exact (half_derivative p J H (ball_subset_closedBall U)).trans (le_add_of_nonneg_right one_pos.le)
  exact ⟨fun _ v ↦ (A _ v).1,fun _ v ↦ (A _ v).2.1,fun _ v ↦ (A _ v).2.2⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
