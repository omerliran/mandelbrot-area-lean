module

public import MandelbrotArea.SurgeryFlightPressureForward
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
# Recovering the normalized forward map from convergent inverse charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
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

public lemma recover (s : InfiniteReturns c)
    (h : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K) (m : ‖y‖ < 1)
    (e : z^2 = G y) (d : 0 < ε) (i : Tendsto I q₀ l) (w : Tendsto W q₀ (𝓝 z)) :
    ∀ᶠ a in q₀, ∃ u ∈ ball y ε, ‖u‖ < 1 ∧ (W a)^2 = Y (I a) u ∧
      forward c (critical (κ₀ (I a)) c) (V₁ (I a)) (ν₀ (I a)) (W a) = u := by
  let t := min ε (1-‖y‖)
  have t₀ : 0 < t := lt_min d (sub_pos.mpr m)
  have U : ball y t ⊆ ball (0:ℂ) 1 := ball_subset_ball' (by
    rw [dist_zero_right]
    linarith only [show t ≤ 1-‖y‖ from min_le_right _ _])
  have g := h.family
  have a : 0 < ‖deriv G y‖ := norm_pos_iff.mpr
    (g.injective.deriv_ne_zero isOpen_ball (mem_ball_zero_iff.mpr m)
      (g.analytic _ (mem_ball_zero_iff.mpr m)))
  have T := (h.chart _ m).comp i tendsto_const_nhds
  have V := (h.slope _ m).comp i tendsto_const_nhds
  have j : dist (z^2) (G y) < t*‖deriv G y‖/4 := by
    rw [e,dist_self]
    positivity
  have A := Tendsto.eventually_lt ((w.pow 2).dist T)
    ((V.norm.const_mul t).div_const 4) j
  filter_upwards [A] with b t₁
  have D := (h.marker (I b)).family
  obtain ⟨u,f,x⟩ := koebe_quarter' (D.analytic.mono U) (D.injective.mono U)
    (mem_ball.mpr t₁)
  have k := mem_ball_zero_iff.mp (U f)
  exact ⟨u,ball_subset_ball (min_le_left _ _) f,k,x.symm,(h.marker _).forward_eq s k x.symm⟩

public lemma forward_limit (s : InfiniteReturns c)
    (h : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K) (m : ‖y‖ < 1)
    (e : z^2 = G y) (i : Tendsto I q₀ l) (w : Tendsto W q₀ (𝓝 z)) :
    Tendsto (fun a ↦ forward c (critical (κ₀ (I a)) c) (V₁ (I a)) (ν₀ (I a)) (W a))
      q₀ (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε d
  filter_upwards [recover s h m e d i w] with a t
  obtain ⟨u,g,_,_,k⟩ := t
  rw [k]
  exact mem_ball.mp g

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
