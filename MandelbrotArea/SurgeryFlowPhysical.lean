module

public import MandelbrotArea.SurgeryFlowIterate
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# From the hyperbolic derivative back to the spatial derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


namespace Model

variable (d : Model c p n U W φ ψ f w)
include d

public lemma transfer (a : AnalyticOnNhd ℂ g Renorm.disk) (u : MapsTo g Renorm.disk Renorm.disk)
    (l : g (w^2) = w^2)
    (q : ∀ z ∈ Renorm.disk, (quad c)^[m] (tailChart c n U ψ z) = tailChart c n U ψ (g z))
    (e : 0 < gain g 0) :
    (1-‖mulAt c p (n+1)‖)^2 * gain g 0 ≤ 64 * ‖dyn c m‖ := by
  have h := d.toCharts
  have y := u Charts.center_mem
  have j := mem_ball_zero_iff.mp y
  have t : track c n U ψ m =ᶠ[𝓝 0] (tailChart c n U ψ ∘ g) := by
    filter_upwards [isOpen_ball.eventually_mem Charts.center_mem] with z b using q z b
  have r := t.deriv_eq
  rw [h.track_deriv,deriv_comp _ (h.tail_analytic _ y).differentiableAt
    (a _ Charts.center_mem).differentiableAt] at r
  have k : ‖dyn c m‖ * ‖deriv (tailChart c n U ψ) 0‖ =
      ‖deriv (tailChart c n U ψ) (g 0)‖ * ‖deriv g 0‖ := by
    rw [← norm_mul,← norm_mul,r]
  have v : 0 < ‖deriv (tailChart c n U ψ) 0‖ := norm_pos_iff.mpr
    (h.tail_inj.deriv_ne_zero isOpen_ball Charts.center_mem (h.tail_analytic _ Charts.center_mem))
  have s : (1-‖mulAt c p (n+1)‖)/2 ≤ room (g 0) := by
    have b := Circuit.after a u d.inside l
      (d.toModel.upper_mul.trans_lt (by linarith only [d.unit])) d.upper
    unfold room
    linarith only [b,d.toModel.upper_mul]
  have c₀ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith only [d.unit]) s 2) e.le
  have e₀ : room (g 0) * gain g 0 = ‖deriv g 0‖ := by
    rw [gain,mul_div_cancel₀ _ (positive j).ne',room]
    norm_num
  have u₀ := (Univalent.reverse_growth h.tail_analytic h.tail_inj j).2
  have v₀ : room (g 0)*‖deriv (tailChart c n U ψ) 0‖ ≤
      16*‖deriv (tailChart c n U ψ) (g 0)‖ := by
    have b : room (g 0) ≤ 2*(1-‖g 0‖) := (Fringe.defect j).2
    linarith only [mul_le_mul_of_nonneg_right b v.le,u₀]
  rw [sq (room (g 0)),mul_assoc,e₀] at c₀
  apply le_of_mul_le_mul_right _ v
  linarith only [k,mul_le_mul_of_nonneg_right c₀ v.le,
    mul_le_mul_of_nonneg_right v₀ (norm_nonneg (deriv g 0))]

end Model

end Flow

end
end MandelbrotArea.Periods.Surgery
