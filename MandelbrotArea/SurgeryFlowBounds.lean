module

public import MandelbrotArea.SurgeryFlowCore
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
# Lower bounds for hyperbolic derivative factors along the orbit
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

public lemma w_bounds : 1/4 ≤ ‖w‖ ∧ (1-‖w‖)^2 ≤ 2*(1-‖mulAt c p (n+1)‖) := by
  have b : ‖mulAt c p (n+1)‖*(1+‖w‖^2) ≤ 2*‖w‖ := by
    rw [← d.toModel.tangent,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) d.toModel.pick
  constructor
  · linarith only [d.half,b,mul_nonneg (norm_nonneg (mulAt c p (n+1))) (sq_nonneg ‖w‖)]
  have v := pow_le_one₀ (norm_nonneg _) d.w_lt.le (n:=2)
  linarith only [b,mul_nonneg (sub_nonneg.mpr d.unit.le) (sub_nonneg.mpr v)]

public lemma f_bounds (e : Core w z) : 1/12 ≤ ‖f z‖ ∧
    (1-‖f z‖)^2 ≤ 4*(1-‖mulAt c p (n+1)‖) +
      8*(Real.log (gap (w^2) ((f z)^2)) - Real.log (gap (w^2) z)) := by
  have v := mem_ball_zero_iff.mp (d.maps (mem_ball_zero_iff.mpr e.disk))
  have y := lower d.w_lt v ((d.step e).trans e.radius)
  have t := pow_le_pow_left₀ (sub_nonneg.mpr v.le)
    (show 1-‖f z‖ ≤ 1-‖w‖+‖w-f z‖ by linarith only [norm_sub_norm_le w (f z)]) 2
  exact ⟨by linarith only [d.w_bounds.1,y],by
    linarith only [d.w_bounds.2,d.variation e,t,sq_nonneg ((1-‖w‖)-‖w-f z‖)]⟩

public lemma near (e : Core w z) :
    1 - gain f z ≤ (1-‖mulAt c p (n+1)‖)/8 := by
  have v := centered d.analytic d.maps d.a_lt e.disk
  have t := sub_pos.mpr d.unit
  rcases le_total (1 - gain f z) 0 with y|y
  · exact y.trans (by positivity)
  have j := d.toModel.upper_w.trans ((Fringe.defect d.w_lt).1.trans (sub_le_sub_left e.radius _))
  have q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) j 2) y
  apply le_of_mul_le_mul_left _ (pow_pos t 2)
  linarith only [v,q,d.slight]

public lemma gain_pos (e : Core w z) : 0 < gain f z := by linarith only [d.near e,d.half]

public lemma gain_log (e : Core w z) :
    -Real.log (gain f z) ≤ 1-‖mulAt c p (n+1)‖ := by
  have p := d.gain_pos e
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at l
  apply le_of_mul_le_mul_right _ p
  have v := mul_le_mul_of_nonneg_right l p.le
  rw [sub_mul,inv_mul_cancel₀ p.ne'] at v
  have y : 1/2 ≤ gain f z := by linarith only [d.near e,d.half]
  linarith only [v,d.near e,mul_le_mul_of_nonneg_left y (sub_nonneg.mpr d.unit.le),d.unit]

end Model

end Flow

end
end MandelbrotArea.Periods.Surgery
