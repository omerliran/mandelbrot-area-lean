module

public import MandelbrotArea.PeriodicPressure
public import MandelbrotArea.InverseLoss
public import MandelbrotArea.PostcriticalExpansion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separation of fixed points with a common disk free of critical values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

@[expose] public def raySize (c : ℂ) (m : ℕ) (R : ℝ) (z : ℂ) :=
  R * ‖mulAt c z m‖⁻¹

public lemma center_slope (h : Pullback c z m R g) (v : g 0 = z) :
    ‖deriv g 0‖ = raySize c m R z := by
  have t := h.slope Charts.center_mem
  rw [v] at t
  have p := left_ne_zero_of_mul (t.trans_ne h.pos.ne')
  rw [raySize,← div_eq_mul_inv,eq_div_iff p,mul_comm,t]

public lemma fixed_apart (p : 0 < R) (d : misses c z R)
    (e : (quad c)^[m] z = z) (f : (quad c)^[m] w = w)
    (t : 4 < ‖mulAt c z m‖) (b : w ≠ z) :
    raySize c m R z / 4 ≤ dist w z := by
  obtain ⟨g,h,v⟩ := pullback p d e
  have k := center_slope h v
  have l : 4 * ‖deriv g 0‖ < R := by
    rw [k,raySize,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by linarith)]
    linarith [mul_lt_mul_of_pos_right t p]
  by_contra! a
  obtain ⟨y,u,rfl⟩ := koebe_quarter h.ana h.inj
    (show w ∈ ball (g 0) (‖deriv g 0‖ / 4) from mem_ball.mpr (by rwa [v,k]))
  have r : dist (g y) z = R * ‖y‖ := by
    conv_lhs => lhs; rw [← f,h.solves y u]
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  have j : ‖y‖ < 1/2 := by
    rw [← k,r] at a
    exact lt_of_mul_lt_mul_left (by linarith : R*‖y‖ < R*(1/2)) p.le
  have o : 0 < ‖y‖ := pos_of_mul_pos_right (r ▸ dist_pos.mpr b) p.le
  have q := Univalent.growth h.ana h.inj (mem_ball_zero_iff.mp u)
  rw [← dist_eq_norm,v,r,le_div_iff₀ (by nlinarith : 0 < (1-‖y‖)^2)] at q
  have g' := mul_le_mul_of_nonneg_left (show 1/4 ≤ (1-‖y‖)^2 by nlinarith) (mul_pos p o).le
  linarith only [q,g',mul_lt_mul_of_pos_right l o]

public lemma using_small (h : Pullback c z m R g) (v : g 0 = z) (k : ‖w‖ ≤ 1/64) :
    g w ∈ ball z (raySize c m R z / 16) := by
  have b := Contraction.short_growth h.ana h.inj k
  have p : 0 < ‖deriv g 0‖ :=
    pos_of_mul_pos_right ((h.slope Charts.center_mem).symm ▸ h.pos) (norm_nonneg _)
  rw [v] at b
  rw [mem_ball,← center_slope h v]
  linarith

end
end MandelbrotArea.Periods.Susceptibility
