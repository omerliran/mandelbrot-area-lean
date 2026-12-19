module

public import MandelbrotArea.RimReturnBarrierPlaneMaximum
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
# Uniqueness from radial projection of a continuous zero set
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
namespace Barrier
open Pushforward.Rings
variable {Z : ℕ → ℂ}

open Pushforward

public theorem nodes (p : 0 < R) (h : ∀ r, 0 < r → r ≤ R → ∃ z, dist z x = r ∧ f z = 0)
    (j : 0 < k) : ∃ Z, Nodes Z k x R ∧ ∀ i ∈ Rings.indices k, f (Z i) = 0 := by
  have v : 0 < (k:ℝ) := by exact_mod_cast j
  have g (i : ℕ) : ∃ z, i ∈ Rings.indices k →
      dist z x = R/(k:ℝ)^2*(i:ℝ)^2 ∧ f z = 0 := by
    by_cases e : i ∈ Rings.indices k
    · have t : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i from (Rings.mem.mp e).1)
      have w : R/(k:ℝ)^2*(i:ℝ)^2 ≤ R := by
        apply le_trans _ (div_mul_cancel₀ R (sq_pos_of_pos v).ne').le
        gcongr
        exact (Rings.mem.mp e).2
      obtain ⟨z,u⟩ := h _ (by positivity) w
      exact ⟨z,fun _ ↦ u⟩
    exact ⟨0,fun w ↦ (e w).elim⟩
  choose Z F using g
  exact ⟨Z,⟨j,p,fun i u ↦ (F i u).1⟩,fun i u ↦ (F i u).2⟩

/-- A continuous function holomorphic off its zero set must vanish
on the inner disk if the zero set meets every inner circle. -/
public theorem zeros (p : 0 < R)
    (h : ∀ z ∈ closedBall x (5*R), f z ≠ 0 → AnalyticAt ℂ f z)
    (e : ContinuousOn f (closedBall x (5*R)))
    (a : ∀ r, 0 < r → r ≤ R → ∃ z, dist z x = r ∧ f z = 0)
    (w : dist y x ≤ R) : f y = 0 := by
  have K := isCompact_closedBall x (5*R)
  obtain ⟨C,b⟩ := K.exists_bound_of_continuousOn e
  let B := max 1 C
  have q : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have t : Tendsto (fun m : ℕ ↦ B*(1/2:ℝ)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  refine norm_le_zero_iff.mp (ge_of_tendsto t (Eventually.of_forall fun m ↦ ?_))
  obtain ⟨δ,r,l⟩ := Metric.uniformContinuousOn_iff.mp
    (K.uniformContinuousOn_of_continuous e) _ (low_pos q m)
  obtain ⟨k,j⟩ := exists_nat_gt (R/δ)
  have k₀ := (div_pos p r).trans j
  have k₁ : 0 < k := by exact_mod_cast k₀
  have v : R/(k:ℝ)^2 < δ := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ r).mp j).trans_le (by
      have i : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from k₁)
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ i (by decide : 2 ≠ 0)) r.le)
  obtain ⟨Z,A,F⟩ := nodes p a k₁
  refine suppress A q (fun z u ↦ (b z u).trans (le_max_right _ _)) h e ?_ w
  intro z k₀ g i m₀
  by_contra! o
  have y₀ : Z i ∈ closedBall x (5*R) :=
    mem_closedBall.mpr (by linarith only [A.bound m₀,p])
  have d := l z k₀ (Z i) y₀ (o.trans v)
  rw [F i m₀,dist_zero_right] at d
  exact d.not_ge g

end Barrier

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
