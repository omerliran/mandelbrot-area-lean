module

public import MandelbrotArea.RimReturnChartFloor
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
# A local bound on every visit in the presence of a nonzero regular limit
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
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
public lemma patch (g : IsPreconnected O) (m : (0:ℂ) ∈ O)
    (h : AnalyticOnNhd ℂ H O) (n : ¬EqOn H 0 O)
    (e : 0 < t) (w : ∀ x, 0 < ‖x‖ → ‖x‖ < t → Regular l Y H x)
    (d : 0 < r) : ∃ x, ‖x‖ < r ∧ H x ≠ 0 ∧ Regular l Y H x := by
  have a : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z ≠ 0 :=
    not_frequently.mp (fun f ↦ n (h.eqOn_zero_of_preconnected_of_frequently_eq_zero g m f))
  obtain ⟨x,u,v,j,q⟩ := (a.and (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds _ d)).and
      (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds _ e))))).exists
  exact ⟨x,mem_ball_zero_iff.mp j,u,w _ (norm_pos_iff.mpr v) (mem_ball_zero_iff.mp q)⟩

/-- Both conclusions hold for the full finite orbit. No convergence
at the origin is required. -/
public theorem visit_bound (s₀ : InfiniteReturns c) (b : 1 ≤ B)
    (L : Tested c κ₀ l Z₀ B) (g : IsPreconnected O) (m : (0:ℂ) ∈ O)
    (h : AnalyticOnNhd ℂ H O) (n : ¬EqOn H 0 O) (e : 0 < t)
    (w : ∀ x, 0 < ‖x‖ → ‖x‖ < t → Regular l (forms c κ₀ Z₀) H x)
    (a : 1 ≤ T) (K : IsCompact W)
    (v : ∀ y ∈ W, Regular l (forms c κ₀ Z₀) H y) :
    ∃ ε : ℝ, ∃ M : ℕ, 0 < ε ∧ ∀ᶠ i in l,
    ∀ I : Finset ℕ, (∀ j ∈ I, j ≤ κ₀ i ∧ ‖critical j c‖ ≤ T*‖critical (κ₀ i) c‖ ∧
      ∃ y ∈ W, dist (critical j c/critical (κ₀ i) c) y < ε) →
    (∀ j ∈ I, ε ≤ ‖dyn c (j+1)‖) ∧ I.card ≤ M := by
  obtain ⟨r,p,A⟩ := strong s₀ b L
  obtain ⟨x,d,f,k⟩ := patch g m h n e w p
  obtain ⟨ε,l₀,J⟩ := A d f k K v
  obtain ⟨M,u⟩ := Sweep.count b a l₀
  refine ⟨ε,M,l₀,?_⟩
  filter_upwards [J] with i F I l
  have z (j) (q : j ∈ I) : ε ≤ ‖dyn c (j+1)‖ := by
    obtain ⟨r,_,y,t,j₀⟩ := l j q
    exact F j r y t j₀
  exact ⟨z,u s₀ (L.shield i) fun j q ↦ ⟨(l j q).1,(l j q).2.1,z j q⟩⟩

public theorem all_visits (s₀ : InfiniteReturns c) (b : 1 ≤ B)
    (L : Tested c κ₀ l Z₀ B) (g : IsPreconnected O) (m : (0:ℂ) ∈ O)
    (h : AnalyticOnNhd ℂ H O) (n : ¬EqOn H 0 O)
    (a : 1 ≤ T)
    (v : ∀ y : ℂ, y ≠ 0 → ‖y‖ ≤ T → Regular l (forms c κ₀ Z₀) H y) :
    ∃ ε : ℝ, ∃ M : ℕ, 0 < ε ∧ ∀ᶠ i in l,
    ∀ I : Finset ℕ, (∀ j ∈ I, j ≤ κ₀ i ∧ ‖critical j c‖ ≤ T*‖critical (κ₀ i) c‖) →
    (∀ j ∈ I, ε ≤ ‖dyn c (j+1)‖) ∧ I.card ≤ M := by
  obtain ⟨A,u,C⟩ := FlightWindow.source b
  have u₀ := one_pos.trans_le u
  let W := closedBall (0:ℂ) T ∩ {y | 1/A ≤ ‖y‖}
  have k : IsCompact W := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨ε,M,p,F⟩ := visit_bound s₀ b L g m h n (one_pos.trans_le a)
    (fun y t r ↦ v _ (norm_pos_iff.mp t) r.le) a k
    (fun y l ↦ v _ (norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < 1/A) l.2))
      (mem_closedBall_zero_iff.mp l.1))
  refine ⟨ε,M,p,?_⟩
  filter_upwards [F] with i D I J
  have z := C s₀ (L.shield i) (norm_nonneg _)
  apply D
  intro j P
  obtain ⟨r,f⟩ := J j P
  refine ⟨r,f,_,?_,(dist_self _).trans_lt p⟩
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · rw [norm_div,div_le_iff₀ z.pos]
    exact f
  change 1/A ≤ ‖critical j c/critical (κ₀ i) c‖
  rw [norm_div,div_le_div_iff₀ u₀ z.pos,one_mul,mul_comm]
  exact z.earlier j r

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
