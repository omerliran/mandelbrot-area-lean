module

public import MandelbrotArea.RimReturnPlaneExchangeVisible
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
# Uniform room to shift the center of a normalized disk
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
public lemma Fast.shrink (t : Fast c U o r d) (m : closedBall y R ⊆ closedBall o r) :
    Fast c U y R d := fun _ q _ p h ↦ t _ (m q) _ p (m h)

public lemma local_scale (o : ℂ) (p : 0 < r) (q : 0 < d) (m : 0 < t) :
    ∃ R, 0 < R ∧ 2*R ≤ t ∧ 4*R ≤ r ∧
    ∀ y ∈ ball o (R/4), LocalScale y (r/2) d R := by
  let A := 64*(‖o‖+2)
  have a : 0 < A := by unfold A; positivity
  let R := min 1 (min (t/2) (min (r/4) (min (d/10^10) (d*(r/2)/A))))
  have v : 0 < R := by unfold R; positivity
  have g : R ≤ 1 := min_le_left _ _
  have l := min_le_right (1:ℝ) (min (t/2) (min (r/4) (min (d/10^10) (d*(r/2)/A))))
  have e : R ≤ t/2 := l.trans (min_le_left _ _)
  have f : R ≤ r/4 := (l.trans (min_le_right _ _)).trans (min_le_left _ _)
  have j : R ≤ min (d/10^10) (d*(r/2)/A) :=
    (l.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨R,v,by linarith only [e],by linarith only [f],?_⟩
  intro y u
  refine ⟨v,by linarith only [f],by linarith only [j.trans (min_le_left _ _)],?_⟩
  have i : ‖y‖+R ≤ ‖o‖+2 := by
    linarith only [mem_ball.mp u,g,dist_triangle y o 0,dist_zero_right y,dist_zero_right o]
  have k := (le_div_iff₀ a).mp (j.trans (min_le_right _ _))
  unfold A at k
  linarith only [k,mul_le_mul_of_nonneg_left i v.le]

public lemma LocalScale.zoomed (h : LocalScale y (r/2) d R) (p : 0 < ‖u‖) :
    LocalScale (u*y) (‖u‖*(r/2)) (‖u‖*d) (‖u‖*R) := by
  refine ⟨mul_pos p h.pos,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h.small p.le]
  · linarith only [mul_le_mul_of_nonneg_left h.wide p.le]
  rw [norm_mul]
  linarith only [mul_le_mul_of_nonneg_left h.margin (sq_nonneg ‖u‖)]

public lemma shift (p : 0 < ‖u‖) (a : dist y o ≤ R/4) (t : 4*R ≤ r) :
    closedBall (u*y) (‖u‖*(r/2)) ⊆ closedBall (u*o) (‖u‖*r) := by
  have i : dist (u*y) (u*o) = ‖u‖*dist y o := by
    rw [dist_eq_norm,← mul_sub,norm_mul,dist_eq_norm]
  apply closedBall_subset_closedBall'
  rw [i]
  linarith only [mul_le_mul_of_nonneg_left a p.le,mul_le_mul_of_nonneg_left t p.le,
    mul_nonneg p.le (dist_nonneg (x:=y) (y:=o))]

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
