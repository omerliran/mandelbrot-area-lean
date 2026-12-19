module

public import MandelbrotArea.RimReturnBarrierPlaneCompare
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
# Suppressing a bounded function near a zero on every sphere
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
@[expose] public def low (B : ℝ) (m : ℕ) := B*(ratio/4)^m

public lemma low_pos (p : 0 < B) (m : ℕ) : 0 < low B m := by
  have := ratio_pos
  unfold low
  positivity

public lemma low_le (p : 0 ≤ B) (m : ℕ) : low B m ≤ B*(1/2)^m := by
  have r := ratio_pos
  have u : ratio/4 ≤ 1/2 := by
    unfold ratio
    have h := pow_le_pow_left₀ zero_le_one (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)) 2
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),div_le_iff₀ (by positivity)]
    linarith only [h]
  unfold low
  gcongr

public theorem suppress (Ω : Nodes Z k x R)
    (q : 0 < B) (b : ∀ z ∈ closedBall x (5*R), ‖f z‖ ≤ B)
    (h : ∀ z ∈ closedBall x (5*R), f z ≠ 0 → AnalyticAt ℂ f z)
    (c₀ : ContinuousOn f (closedBall x (5*R)))
    (u : ∀ z ∈ closedBall x (5*R), low B m ≤ ‖f z‖ →
      ∀ i ∈ Rings.indices k, R/(k:ℝ)^2 ≤ dist z (Z i))
    (w : dist y x ≤ R) : ‖f y‖ ≤ B*(1/2)^m := by
  have r₀ := Ω.pos
  have l₀ := low_pos q m
  have r₁ := ratio_pos
  by_cases a : ‖f y‖ ≤ low B m
  · exact a.trans (low_le q.le _)
  let O := ball x (5*R) ∩ {z | low B m < ‖f z‖}
  have s : O ⊆ ball x (5*R) := inter_subset_left
  have t : closure O ⊆ closedBall x (5*R) :=
    (closure_mono s).trans closure_ball_subset_closedBall
  have g : ∀ z ∈ closure O, low B m ≤ ‖f z‖ := by
    apply closure_minimal (t:={z | z ∈ closedBall x (5*R) ∧ low B m ≤ ‖f z‖})
      (fun z m ↦ ⟨ball_subset_closedBall (s m),m.2.le⟩)
      (isClosed_closedBall.isClosed_le continuousOn_const c₀.norm) |>.trans
    exact fun _ m ↦ m.2
  have v (z) (i : z ∈ closure O) : (ratio*R)^k ≤ ‖product Z k z‖ :=
    Ω.lower (u z (t i) (g z i))
  have d (z) (i : z ∈ closure O) : 0 < ‖product Z k z‖ :=
    lt_of_lt_of_le (by positivity) (v z i)
  have an (z) (i : z ∈ closure O) : AnalyticAt ℂ f z :=
    h z (t i) (norm_pos_iff.mp (l₀.trans_le (g z i)))
  have A : AnalyticOnNhd ℂ (fun z ↦ f z ^ k / product Z k z ^ m) (closure O) :=
    fun z i ↦ ((an z i).pow k).div ((product_analytic _ _ _).pow m)
      (pow_ne_zero m (norm_pos_iff.mp (d z i)))
  have j : y ∈ closure O := subset_closure ⟨mem_ball.mpr
    (by linarith only [w,r₀]),lt_of_not_ge a⟩
  refine Ω.barrier w q.le (d _ j).ne' (Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset s) A.differentiableOn.diffContOnCl ?_ j)
  intro z i
  have e := frontier_subset_closure i
  by_cases m₀ : 5*R ≤ dist z x
  · refine estimate r₀ q.le (by positivity) ?_ (Ω.far m₀)
    simpa [div_self (by positivity : 4*R ≠ 0)] using b z (t e)
  refine estimate r₀ q.le (by positivity) ?_ (v _ e)
  rw [show ratio*R/(4*R)=ratio/4 by field_simp]
  change ‖f z‖ ≤ low B m
  by_contra! l
  apply i.2
  exact mem_interior_iff_mem_nhds.mpr (inter_mem
    (isOpen_ball.mem_nhds (mem_ball.mpr (lt_of_not_ge m₀)))
    ((an z e).continuousAt.norm (lt_mem_nhds l)))

end Barrier

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
