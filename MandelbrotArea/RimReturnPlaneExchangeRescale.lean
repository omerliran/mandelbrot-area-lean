module

public import MandelbrotArea.RimReturnPlaneExchangeScale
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
# The two-disk estimate in normalized coordinates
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
public lemma unzoom (p : u ≠ 0) (a : AnalyticOnNhd ℂ (zoom u F) (closedBall o t)) :
    AnalyticOnNhd ℂ F (closedBall (u*o) (‖u‖*t)) := by
  have e : F = fun z ↦ zoom u F (z/u)/u^2 := by
    funext z
    rw [zoom,mul_div_cancel₀ _ p,mul_div_cancel_left₀ _ (pow_ne_zero _ p)]
  intro z m
  have d : z/u ∈ closedBall o t := by
    rw [mem_closedBall,dist_eq_norm,div_sub' p,norm_div,div_le_iff₀ (norm_pos_iff.mpr p),
      mul_comm t]
    simpa only [mem_closedBall,dist_eq_norm,mul_comm u o] using m
  rw [e]
  exact ((a _ d).comp (f:=fun z ↦ z/u) (analyticAt_id.div_const)).div_const

public lemma shifted (a : dist y o ≤ R/4) (m : 2*R ≤ t) (p : 0 < R) :
    closedBall (u*y) (‖u‖*R) ⊆ closedBall (u*o) (‖u‖*t) := by
  apply closedBall_subset_closedBall'
  rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_left a (norm_nonneg u),
    mul_le_mul_of_nonneg_left m (norm_nonneg u),mul_nonneg (norm_nonneg u) p.le]

public lemma rescaled (e : ‖c‖ ≤ 2) (b : Budget c 0 F X) (f : 0 ≤ X) (v : X ≤ 1)
    (p : 0 < ‖u‖) (a : AnalyticOnNhd ℂ (zoom u F) (closedBall o t))
    (m : MeasurableSet U) (s : U ⊆ ball (0:ℂ) 4) (l : (∫ z in U, ‖F z‖) ≤ C)
    (i : Disjoint (closedBall (u*o) (‖u‖*t)) U)
    (q : closedBall (u*o) (‖u‖*t) ⊆ ball (0:ℂ) 4)
    (g : Fast c U (u*o) (‖u‖*r) (‖u‖*d)) (h : LocalScale y (r/2) d R)
    (k₀ : 2*R ≤ t) (k₁ : 4*R ≤ r)
    (y₁ : dist y o ≤ R/4) (y₂ : ‖zoom u F y‖ ≤ A) (w : z ∈ ball o (R/4)) :
    ‖zoom u F z‖ ≤ (4*10^19*(C+1) + 8*R^2*A)/R^2 := by
  have J := shifted (u:=u) y₁ k₀ h.pos
  have K := unzoom (norm_pos_iff.mp p) a
  have j := (h.zoomed p).quiet (g.shrink (shift p y₁ k₁)) (i.mono_left J)
  have r₀ : u*z ∈ closedBall (u*y) (‖u‖*R/2) := by
    rw [mem_closedBall,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
    have W : dist z y ≤ R/2 := by linarith only [dist_triangle_right z y o,y₁,mem_ball.mp w]
    linarith only [mul_le_mul_of_nonneg_left W p.le]
  have H₀ := local_bound e b f (J.trans q) (K.mono J) m s m s j
    (fun _ m _ _ _ _ ↦ m) r₀
  rw [zoom,norm_mul,norm_pow] at y₂
  rw [zoom,norm_mul,norm_pow,le_div_iff₀ (sq_pos_of_pos h.pos)]
  linarith only [v,l,H₀,mul_le_mul_of_nonneg_left y₂ (sq_nonneg R)]

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
