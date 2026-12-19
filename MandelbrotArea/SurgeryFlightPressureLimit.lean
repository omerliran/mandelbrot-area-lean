module

public import MandelbrotArea.SurgeryFlightPressureRecover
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
# Joint convergence of the normalized deficit in the moving chart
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

@[expose] public def forms (c : ℂ) (κ₀ : ι → ℕ) (Z₀ : ι → ℂ → ℂ) (i : ι) :=
  zoom (critical (κ₀ i) c) (Z₀ i)

public lemma slope_pos (h : Family G K) (m : ‖y‖ < 1) :
    0 < ‖deriv G y‖^2 :=
  sq_pos_of_pos (norm_pos_iff.mpr
    (h.injective.deriv_ne_zero isOpen_ball (mem_ball_zero_iff.mpr m)
      (h.analytic _ (mem_ball_zero_iff.mpr m))))

public lemma loss_limit (s : InfiniteReturns c)
    (h : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K) (m : ‖y‖ < 1)
    (e : z^2 = G y) (i : Tendsto I q₀ l) (w : Tendsto W q₀ (𝓝 z))
    (a : Regular l (forms c κ₀ Z₀) H z) (b : Regular l (forms c κ₀ Z₀) H (v*y)) :
    Tendsto (fun t ↦ loss c (critical (κ₀ (I t)) c) (ν₀ (I t)) (Z₀ (I t)) (W t)) q₀
      (𝓝 (Flight.deficit ((deriv G y)^2*H z) (4*G y*v^2*H (v*y))/‖deriv G y‖^2)) := by
  have D := forward_limit s h m e i w
  have A := (h.slope _ m).comp i D
  have B := (h.chart _ m).comp i D
  have R := h.factor.comp i
  have Q := (A.pow 2).mul (a.comp i w)
  have P := (((B.const_mul 4).mul (R.pow 2))).mul (b.comp i (R.mul D))
  have F := (Q.norm.add (P.sub Q).norm).sub P.norm
  have L := F.div (A.norm.pow 2) (slope_pos h.family m).ne'
  refine L.congr' ?_
  filter_upwards [recover s h m e one_pos i w] with j J
  obtain ⟨u,_,t,f,z⟩ := J
  simp only [Pi.div_apply,Function.comp_apply,z]
  have V := (h.marker _).motion s t f (Z₀ (I j))
  have U := slope_pos (h.marker (I j)).family t
  rw [div_eq_iff U.ne',mul_comm (loss _ _ _ _ _)]
  exact V

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
