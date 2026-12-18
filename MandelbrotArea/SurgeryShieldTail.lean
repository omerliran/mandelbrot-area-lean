module

public import MandelbrotArea.SurgeryShieldInner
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
# Relative distances from late critical returns to all punctures
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public lemma close (d : Capture.Large c p n g U) (t : ‖mulAt c p (n+1)‖^i ≤ 1/16384) :
    1024 * dist ((quad c)^[(n+1)*i] 0) p ≤ ‖deriv g 0‖ := by
  obtain ⟨z,v,j,q⟩ := d.coordinate (show 2*‖mulAt c p (n+1)‖^i < 1 by linarith only [t])
  have l := Univalent.growth d.chart.analytic d.chart.bij.injOn (mem_ball_zero_iff.mp v)
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr (mem_ball_zero_iff.mp v)) 2),d.at_zero,← dist_eq_norm,q] at l
  have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (show 1/2 ≤ 1-‖z‖ by linarith only [t,j]) 2
  linarith only [l,mul_le_mul_of_nonneg_right k (dist_nonneg (x:=(quad c)^[(n+1)*i] 0) (y:=p)),
    mul_le_mul_of_nonneg_left (show ‖z‖ ≤ 1/8192 by linarith only [t,j]) d.pos.le,d.pos]

public lemma relative (d : Capture.Large c p n g U) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (t : ‖mulAt c p (n+1)‖^i ≤ 1/16384) (u : (quad c)^[j] y = 0) :
    dist y p/2 ≤ dist y ((quad c)^[(n+1)*i] 0) ∧
      dist y ((quad c)^[(n+1)*i] 0) ≤ 2*dist y p := by
  have m := close d t
  have o := avoidance d h u
  let a := (quad c)^[(n+1)*i] 0
  exact ⟨by linarith only [m,o,dist_triangle y a p,dist_nonneg (x:=y) (y:=p)],
    by linarith only [m,o,dist_triangle_right y a p,dist_nonneg (x:=y) (y:=p)]⟩

public lemma puncture (d : Capture.Large c p n g U) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (u : (quad c)^[j] y = 0) : ‖p‖ ≤ factor (1-‖mulAt c p (n+1)‖) * dist y p := by
  have t := sub_pos.mpr d.phase.multiplier_lt
  rw [factor,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have l := pow_le_pow_of_le_one t.le (sub_le_self _ (norm_nonneg _)) (show 2 ≤ 7 by decide)
  linarith only [mul_le_mul_of_nonneg_left l (norm_nonneg p),avoidance d h u,
    origin d (by linarith only [h]),dist_nonneg (x:=y) (y:=p)]

end Shield

end
end MandelbrotArea.Periods.Surgery
