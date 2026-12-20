module

public import MandelbrotArea.RimReturnPlaneMotionHeightModel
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
# Local boundedness of the model ratio on the full unit disk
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
open Powers (model model_analytic)

/-- Ratio of the derivatives through the steps immediately after
the two marked visits, in the normalized parameter coordinate. -/
@[expose] public def modelRatio (c : ℂ) (k i j : ℕ) (z : ℂ) :=
  model j (atScale c k z) / model i (atScale c k z)

public lemma ratio_regular (s : InfiniteReturns c) (l : i ≤ k) (j : ℕ) :
    AnalyticOnNhd ℂ (modelRatio c k i j) (ball 0 1) := by
  intro z u
  have P := proximity_pos s.exceptional_mem.2 k
  have W : atScale c k z ∈ ball c (proximity c k) := by
    rw [mem_ball,scale_distance s]
    exact mul_lt_of_lt_one_right P (mem_ball_zero_iff.mp u)
  have Y : AnalyticAt ℂ (atScale c k) z :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)
  exact ((model_analytic j _).div (model_analytic _ _)
    (model_clear (gap_clear c k) W l)).comp Y

public lemma big_model (w : Revisit c k i j T η ε) : η/2 ≤ ‖model i c‖ := by
  have h := w.strong
  rw [critical_step] at h
  rw [model,norm_mul]
  linarith only [h]

public theorem ratio_ceiling (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (p : 0 < r) (q : r < 1) :
    ∃ M : ℝ, ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ}, InfiniteReturns c → Shielded c k B →
      Revisit c k i j T η ε → ∀ z ∈ ball (0:ℂ) r, ‖modelRatio c k i j z‖ ≤ M := by
  obtain ⟨u,a,b⟩ := exists_between q
  let K := max 1 (freeCost (2/(1-u)) (T^2*B))
  let D := r/(u-r)
  have R := p.trans a
  have k₀ : 0 < K := lt_of_lt_of_le one_pos (le_max_left ..)
  refine ⟨K*(Real.exp (2*Real.log (K/(η/2)+1)*D) * (η/2)⁻¹),?_⟩
  intro c k i j ε s h w z g
  let y := atScale c k z
  have P := proximity_pos s.exceptional_mem.2 k
  have l := w.first.le.trans w.last
  have U : dist c y < r*proximity c k := by
    unfold y
    rw [dist_comm,scale_distance s,mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp g) P
  have V : y ∈ ball c (u*proximity c k) := by
    rw [mem_ball,dist_comm]
    exact U.trans (mul_lt_mul_of_pos_right a P)
  have F : dist c y ≤ D*(u*proximity c k-dist c y) := by
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr a)]
    linarith only [mul_lt_mul_of_pos_left U R]
  have N (x : ℂ) (o : x ∈ ball c (u*proximity c k)) : model i x ≠ 0 :=
    model_clear (gap_clear c k) (ball_subset_ball (mul_le_of_le_one_left P.le b.le) o) l
  have Y := inverse_height (f:=model i) (fun _ _ ↦ model_analytic _ _) (mul_pos R P) N
    (fun _ x ↦ (model_cost s b₀ t h l w.bounded R b x).trans (le_max_right ..))
    k₀ (half_pos e) (big_model w) V F
  rw [modelRatio,norm_div,div_eq_mul_inv]
  exact mul_le_mul ((model_cost s b₀ t h w.last w.next R b V).trans (le_max_right ..)) Y
    (by positivity) k₀.le

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
