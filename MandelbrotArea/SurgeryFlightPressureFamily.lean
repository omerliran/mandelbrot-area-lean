module

public import MandelbrotArea.SurgeryFlightPressureCount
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
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A normalized inverse family on the unit disk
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

public structure Family (G : ℂ → ℂ) (K : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ G (ball 0 1)
  injective : InjOn G (ball 0 1)
  base : ‖G 0‖ ≤ K
  upper : ‖deriv G 0‖ ≤ K
  lower : 1 ≤ K*‖deriv G 0‖

namespace Family
variable (h : Family G K)
include h

public lemma pos : 0 < K :=
  pos_of_mul_pos_left (one_pos.trans_le h.lower) (norm_nonneg _)

public lemma bounded (p : 0 < d) (m : ‖z‖+d ≤ 1) :
    ‖G z‖ ≤ K+K/d^2 := by
  have t : ‖z‖ < 1 := by linarith only [m,p]
  have e := Univalent.growth h.analytic h.injective t
  have g : ‖deriv G 0‖*‖z‖/(1-‖z‖)^2 ≤ K/d^2 :=
    div_le_div₀ h.pos.le ((mul_le_of_le_one_right (norm_nonneg _) t.le).trans h.upper) (by positivity)
      (pow_le_pow_left₀ p.le (by linarith only [m]) _)
  linarith only [e,g,h.base,norm_sub_norm_le (G z) (G 0)]

public lemma slope (p : ‖z‖ < 1) : 1-‖z‖ ≤ 8*K*‖deriv G z‖ := by
  have e := (reverse_growth h.analytic h.injective p).2
  linarith only [mul_le_mul_of_nonneg_left e h.pos.le,
    mul_le_mul_of_nonneg_left h.lower (sub_nonneg.mpr p.le)]

public lemma protect (m : ‖x‖ < 1) (w : ‖y‖ < 1)
    (t : ‖x‖+d ≤ 1) (v : d ≤ dist y x) :
    d*(1-‖x‖) ≤ 32*K*dist (G y) (G x) := by
  have S : ball x d ⊆ ball 0 1 := ball_subset_ball' (by rw [dist_zero_right];linarith only [t])
  have n : G y ∉ G '' ball x d := by
    rintro ⟨z,f,e⟩
    exact v.not_gt (mem_ball.mp ((h.injective (S f) (mem_ball_zero_iff.mpr w) e) ▸ f))
  have L : d*‖deriv G x‖/4 ≤ dist (G y) (G x) :=
    le_of_not_gt fun g ↦ n (koebe_quarter' (h.analytic.mono S) (h.injective.mono S) (mem_ball.mpr g))
  rcases le_total 0 d with p|p
  · linarith only [mul_le_mul_of_nonneg_left (h.slope m) p,mul_le_mul_of_nonneg_left L h.pos.le]
  exact (mul_nonpos_of_nonpos_of_nonneg p (sub_nonneg.mpr m.le)).trans (by have := h.pos; positivity)

end Family

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
