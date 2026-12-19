module

public import MandelbrotArea.RimReturnPlaneGrowth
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
# Obstruction to local boundedness of all iterates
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
public lemma grows (g : AnalyticOnNhd ℂ f univ) (d : deriv f 0 = 0)
    (u : f 0 ≠ 0) (e : f a = 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≥ R,
    ∃ t ≥ 4*r, sphere (0:ℂ) t ⊆ f '' ball (0:ℂ) (2*r) := by
  let M := 12*|Punctures.cost 2 2|+5
  have v := norm_pos_iff.mpr u
  let R := max (1+‖a‖) (max ‖f 0‖ (1+2*M*‖a‖^2/‖f 0‖))
  have h : 1+‖a‖ ≤ R := le_max_left _ _
  have h₀ : ‖f 0‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : 1+2*M*‖a‖^2/‖f 0‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,by linarith only [h,norm_nonneg a],?_⟩
  intro r t
  have r₀ := v.trans_le (h₀.trans t)
  by_contra! F
  obtain ⟨x,j,q⟩ := Set.not_subset.mp (F (4*r) le_rfl)
  obtain ⟨y,k,l⟩ := Set.not_subset.mp (F (8*r) (by linarith only [r₀]))
  rw [mem_sphere,dist_zero_right] at j k
  have A := linear g r₀ (h₀.trans t) j k (fun z b ↦
    ⟨fun h ↦ q ⟨z,b,h⟩,fun h ↦ l ⟨z,b,h⟩⟩)
  have w := second g d e (show ‖a‖ < r by linarith only [h,t]) A
  have i : 2*M*‖a‖^2 < r*‖f 0‖ :=
    (div_lt_iff₀ v).mp (by linarith only [h₁,t])
  change ‖f 0‖*r^2 ≤ 2*(M*r)*‖a‖^2 at w
  linarith only [mul_lt_mul_of_pos_right i r₀,w]

public lemma iterates (g : AnalyticOnNhd ℂ f univ) (n : ℕ) :
    AnalyticOnNhd ℂ f^[n] univ := by
  induction n with
  | zero => exact analyticOnNhd_id
  | succ n ih =>
    rw [iterate_succ]
    exact ih.comp g (mapsTo_univ _ _)

public lemma maximum (p : 0 < r) (g : AnalyticOnNhd ℂ f (closedBall c r))
    (b : ∀ z ∈ sphere c r, ‖f z‖ ≤ B) (m : x ∈ ball c r) : ‖f x‖ ≤ B := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (g.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl ?_ (subset_closure m)
  rwa [frontier_ball _ p.ne']

public theorem unbounded (g : AnalyticOnNhd ℂ f univ) (d : deriv f 0 = 0)
    (u : f 0 ≠ 0) (e : f a = 0) :
    ∃ R : ℝ, ∀ B : ℝ, ∃ n : ℕ, ∃ z ∈ ball (0:ℂ) R, B < ‖f^[n] z‖ := by
  obtain ⟨R,p,h⟩ := grows g d u e
  refine ⟨2*R,fun B ↦ ?_⟩
  by_contra! m
  have k (i : ℕ) : ∀ n : ℕ, ∀ z ∈ ball (0:ℂ) (2*(R+i)), ‖f^[n] z‖ ≤ B := by
    induction i with
    | zero => simpa using m
    | succ i ih =>
      have j : R ≤ R+i := le_add_of_nonneg_right (Nat.cast_nonneg i)
      obtain ⟨t,r,l⟩ := h _ j
      intro n z w
      have q := one_pos.trans_le (p.trans j)
      refine maximum (by linarith only [r,q] : 0 < t)
        ((iterates g n).mono (subset_univ _)) ?_
        (ball_subset_ball (by push_cast;linarith only [p,j,r]) w)
      intro y v
      obtain ⟨x,s,rfl⟩ := l v
      exact ih (n+1) x s
  obtain ⟨i,a⟩ := exists_nat_gt ‖(B+1:ℂ)‖
  have j := k i 0 (B+1) (mem_ball_zero_iff.mpr
    (by linarith only [a,p,Nat.cast_nonneg (α:=ℝ) i]))
  change ‖(B+1:ℂ)‖ ≤ B at j
  have w := (Complex.re_le_norm (B+1)).trans j
  norm_num at w

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
