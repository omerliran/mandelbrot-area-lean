module

public import MandelbrotArea.RimReturnPlaneExchangeCoverage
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
# Two inverse branches of nearby depths cannot be uniformly close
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
@[expose] public def Target (o : ℂ) (d : ℝ) (z : ℂ) := o+(d:ℂ)*z

public lemma stretch_target (o z y : ℂ) (p : 0 < d) :
    dist (Target o d z) (Target o d y) = d * dist z y := by
  rw [Target,Target,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg p.le,dist_eq_norm]

public lemma target_base (o : ℂ) (d : ℝ) : Target o d 0 = o := by simp [Target]

public lemma target_inj (o : ℂ) (p : 0 < d) : Injective (Target o d) := by
  intro x y h
  have H := stretch_target o x y p
  rw [h,dist_self,eq_comm,mul_eq_zero] at H
  exact dist_eq_zero.mp (H.resolve_left p.ne')

public lemma target_analytic (o : ℂ) (d : ℝ) :
    AnalyticOnNhd ℂ (Target o d) univ :=
  fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)

@[expose] public def Branch (c u o : ℂ) (d : ℝ) (n : ℕ) (G : ℂ → ℂ) :=
  ∀ z ∈ ball (0:ℂ) 1, (quad c)^[n] (u*G z) = u*Target o d z

/-- Witnesses at times differing by at most the shield duration suffice. -/
public lemma meeting (g : Family G K) (q : 0 < η) (h : η ≤ 1/2)
    (p : ‖z‖ ≤ 1/2) (a : dist (H z) (G z) < η/(64*K)) :
    ∃ w ∈ ball (0:ℂ) 1, dist w z < η ∧ G w = H z := by
  have i := g.pos
  have t := g.slope (show ‖z‖ < 1 by linarith only [p])
  have e : ball z η ⊆ ball (0:ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right];linarith only [p,h])
  have l : dist (H z) (G z) < η*‖deriv G z‖/4 := by
    rw [lt_div_iff₀ (show 0 < 64*K by positivity)] at a
    apply lt_of_mul_lt_mul_left _ i.le
    linarith only [a,mul_le_mul_of_nonneg_left t q.le,mul_le_mul_of_nonneg_left p q.le]
  obtain ⟨w,b,k⟩ := koebe_quarter' (g.analytic.mono e) (g.injective.mono e)
    (mem_ball.mpr l)
  exact ⟨w,e b,mem_ball.mp b,k⟩

public lemma coincidence (v : u ≠ 0) (p : 0 < d) (g : Family G K)
    (b : Branch c u o d n G) (f : Branch c u o d n H) (q : 0 < η) (h : η ≤ 1/2)
    (a : ∀ z : ℂ, ‖z‖ ≤ 1/2 → dist (H z) (G z) < η/(64*K)) :
    EqOn G H (closedBall 0 (1/2)) := by
  intro z m
  have e := mem_closedBall_zero_iff.mp m
  obtain ⟨w,j,_,U⟩ := meeting g q h e (a z e)
  have V := b _ j
  rw [U,f z (mem_ball_zero_iff.mpr (by linarith only [e]))] at V
  have r := target_inj o p (mul_left_cancel₀ v V)
  rwa [← r] at U

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
