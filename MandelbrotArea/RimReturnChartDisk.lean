module

public import MandelbrotArea.RimReturnChartSection
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Disk tests for analytic limits with a return of the inverse square relation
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

/-- A return of the marked chart on a smaller disk is enough. -/
public theorem disk [l.NeBot] (s : InfiniteReturns c)
    (b : 1 ≤ B) (k : 1 ≤ K) (T : Tested c κ₀ l Z₀ B)
    (a : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (u₀ : IsPreconnected O) (h : AnalyticOnNhd ℂ H O)
    (o : IsOpen U) (u : Dense U) (m : 0 < t)
    (w : ∀ x : ℂ, (0 < ‖x‖ ∧ ‖x‖ < t) ∨ x ∈ U →
      Regular l (forms c κ₀ Z₀) H x)
    (d : ‖p‖ < τ) (f : τ ≤ 1)
    (g : region G (ball 0 τ) ⊆ O)
    (j : ball 0 (τ*‖v‖) ⊆ O)
    (r₀ : 0 < r) (r₁ : r < τ)
    (y : ∀ x : ℂ, ‖x‖ ≤ r → ‖G x‖ ≤ (r*‖v‖)^2) :
    EqOn H 0 O := by
  let D : Set ℂ := ball 0 τ
  have D₀ : p ∈ D := mem_ball_zero_iff.mpr d
  have f₀ : D ⊆ ball 0 1 := ball_subset_ball f
  have v₀ := one_pos.trans_le a.scale
  have v₁ := norm_pos_iff.mp v₀
  have v₂ : G 0 ≠ 0 := by
    have e := root_size s T a
    intro i
    exact (zero_lt_one : (0:ℝ) < 1).not_ge (by simpa [i] using e)
  have y₀ : Span G v D O := by
    refine ⟨isOpen_ball,(convex_ball _ _).isPreconnected,⟨p,D₀,a.zero⟩,
      a.family.analytic.mono f₀,a.family.injective.mono f₀,g,?_⟩
    intro x e
    apply j
    rw [mem_ball_zero_iff,norm_mul,mul_comm ‖v‖]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp e) v₀
  have y₁ : Return G v D O (closedBall 0 (r*‖v‖)) := by
    refine ⟨y₀,v₁,v₂,isCompact_closedBall _ _,
      (closedBall_subset_ball (mul_lt_mul_of_pos_right r₁ v₀)).trans j,
      mem_closedBall_self (by positivity),?_⟩
    intro x e
    have z : ‖x/v‖ ≤ r := by
      rw [norm_div,div_le_iff₀ v₀]
      exact mem_closedBall_zero_iff.mp e
    refine ⟨mem_ball_zero_iff.mpr (z.trans_lt r₁),?_⟩
    intro l i
    apply mem_closedBall_zero_iff.mpr
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [← norm_pow,i]
    exact y _ z
  obtain ⟨V,A,P,F,Q⟩ := detected s b k T a isOpen_ball D₀ f₀ o u m w
  exact y₁.vanish u₀ h A P F Q

/-- No growth assumption on the entire limit. -/
public theorem entire [l.NeBot] (s : InfiniteReturns c)
    (b : 1 ≤ B) (k : 1 ≤ K) (T : Tested c κ₀ l Z₀ B)
    (a : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (h : AnalyticOnNhd ℂ H univ)
    (o : IsOpen U) (u : Dense U) (m : 0 < t)
    (w : ∀ x : ℂ, (0 < ‖x‖ ∧ ‖x‖ < t) ∨ x ∈ U →
      Regular l (forms c κ₀ Z₀) H x)
    (r₀ : 0 < r) (r₁ : r < 1)
    (y : ∀ x : ℂ, ‖x‖ ≤ r → ‖G x‖ ≤ (r*‖v‖)^2) : H = 0 := by
  have j := disk s b k T a isPreconnected_univ h o u m w a.inside
    le_rfl (subset_univ _) (subset_univ _) r₀ r₁ y
  exact funext fun x ↦ j (mem_univ x)

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
