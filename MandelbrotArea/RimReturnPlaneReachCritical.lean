module

public import MandelbrotArea.RimReturnPlaneReachCarry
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
# A quadratic estimate for the critical puncture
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

public theorem central_scale (Ω : Source c k r R A B δ) (w : ℂ) :
    dist (quad c (critical k c*w)) c = A*‖w‖^2*R := by
  rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow,norm_mul,Ω.final,mul_pow,← Ω.scale]
  ring

public theorem central (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < ν) (w₀ : 16*ν ≤ 1)
    (Ω : Source c k r R A B δ) (j₀ : i ≤ k) (g : η ≤ ‖dyn c (i+1)‖)
    (h : ‖Moment.point c k i‖ ≤ T) (v : A*‖w‖^2 < ν)
    (y : 0 < μ) (u : 16*μ ≤ 1) (d : μ ≤ A*‖w‖^2) :
    μ*η/(16*T*A) < dist ((quad c)^[i+1] (critical k c*w)/critical k c) (Moment.point c k i) ∧
    dist ((quad c)^[i+1] (critical k c*w)/critical k c) (Moment.point c k i) ≤ 8*ν*T := by
  have V : quad c (critical k c*w) ∈ ball c (ν*R) := by
    rw [mem_ball,central_scale Ω]
    exact mul_lt_mul_of_pos_right v Ω.clear.pos
  rw [iterate_succ_apply]
  refine ⟨lt_of_not_ge (fun m ↦ ?_),entry Ω j₀ h e w₀ V⟩
  have W := inverse t a y u Ω j₀ g h (shrink Ω w₀ V) m
  rw [mem_ball,central_scale Ω] at W
  exact W.not_ge (mul_le_mul_of_nonneg_right d Ω.clear.pos.le)

public lemma quad_small (a : 1 ≤ A) (q : 0 < ν) :
    ∃ d : ℝ, 0 < d ∧ ∀ w : ℂ, ‖w‖ ≤ 2*d → A*‖w‖^2 < ν := by
  have r := one_pos.trans_le a
  let d := Real.sqrt (ν/A)/4
  have e : 0 < d := by unfold d; positivity
  refine ⟨d,e,fun w h ↦ ?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) r.le)
  unfold d
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [q]

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
