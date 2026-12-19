module

public import MandelbrotArea.RimReturnChartVisitBound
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
# Two omitted values and a fixed point for even entire functions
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
/-- An affine form of the two omitted values bound. -/
public lemma two (p : 0 < r) (e : a ≠ b)
    (g : AnalyticOnNhd ℂ f (ball c (2*r)))
    (m : ∀ z ∈ ball c (2*r), f z ≠ a ∧ f z ≠ b)
    (j : x ∈ closedBall c r) (u : y ∈ closedBall c r)
    (t : 1 ≤ B) (k : ‖f x - a‖ ≤ B*‖b-a‖) :
    ‖f y - a‖ ≤ Punctures.cost 2 B*‖b-a‖ := by
  let G := fun z ↦ (f z-a)/(b-a)
  have d : b-a ≠ 0 := sub_ne_zero.mpr e.symm
  have D := norm_pos_iff.mpr d
  have l : Core c (2*r) r r 2 := ⟨p,by linarith,by linarith⟩
  have A : Omits G c (2*r) := by
    refine ⟨fun z h ↦ ((g z h).sub analyticAt_const).div_const,
      fun z h ↦ div_ne_zero (sub_ne_zero.mpr (m z h).1) d,?_⟩
    intro z h q
    exact (m z h).2 (sub_left_inj.mp ((div_eq_one_iff_eq d).mp q))
  rw [← div_le_iff₀ D,← norm_div] at k ⊢
  exact l.apply (f:=G) (x:=y) j u A t k

public theorem omits_bounded (e : a ≠ b)
    (g : AnalyticOnNhd ℂ f univ) (m : ∀ z, f z ≠ a ∧ f z ≠ b) :
    ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C := by
  let B := max 1 (‖f 0-a‖/‖b-a‖)
  have w : ‖f 0-a‖ ≤ B*‖b-a‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e.symm))).mp (le_max_right _ _)
  refine ⟨Punctures.cost 2 B*‖b-a‖+‖a‖,fun z ↦ ?_⟩
  have p : 0 < ‖z‖+1 := by positivity
  have y := two p e (g.mono (subset_univ _)) (fun z _ ↦ m z)
    (mem_closedBall_self p.le) (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_right one_pos.le))
    (le_max_left _ _) w
  exact (norm_le_norm_sub_add (f z) a).trans (add_le_add_left y _)

/-- Passing to exponential coordinates only needs the boundedness
conclusion. A fixed point at the origin is allowed. -/
public theorem fixed (g : AnalyticOnNhd ℂ f univ) (h : ∀ z, f (-z) = f z) :
    ∃ z, f z = z := by
  by_contra! n
  let G (z : ℂ) := f (Complex.exp z)/Complex.exp z
  have k : AnalyticOnNhd ℂ G univ := fun z _ ↦
    ((g _ (mem_univ _)).comp (analyticAt_id.cexp (x:=z))).div
      (analyticAt_id.cexp (x:=z)) (Complex.exp_ne_zero _)
  have m (z : ℂ) : G z ≠ 1 ∧ G z ≠ -1 := by
    refine ⟨fun q ↦ n _ ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp q),fun q ↦ ?_⟩
    apply n (-Complex.exp z)
    rw [h]
    simpa using (div_eq_iff (Complex.exp_ne_zero _)).mp q
  obtain ⟨C,L⟩ := omits_bounded (by norm_num : (1:ℂ) ≠ -1) k m
  have b (z : ℂ) (a : z ≠ 0) : ‖f z‖ ≤ C*‖z‖ := by
    have u := L (Complex.log z)
    unfold G at u
    rwa [Complex.exp_log a,norm_div,div_le_iff₀ (norm_pos_iff.mpr a)] at u
  have t : Tendsto (fun z : ℂ ↦ C*‖z‖) (𝓝[≠] 0) (𝓝 (C*‖(0:ℂ)‖)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.norm.const_mul _))
  have w := le_of_tendsto_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds (g _ (mem_univ 0)).continuousAt.norm.tendsto)
    t (eventually_mem_nhdsWithin.mono b)
  exact n 0 (norm_le_zero_iff.mp (by simpa using w))

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
