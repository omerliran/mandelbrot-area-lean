module

public import MandelbrotArea.SurgeryFlowCentered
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
# Pseudohyperbolic deficit for normalized squaring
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


public lemma identity (w z : ℂ) :
    ‖1+conj w*z‖^2 + ‖w-z‖^2 = (1+‖w‖^2)*(1+‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
    Complex.normSq_conj,Complex.normSq_one,map_mul,Complex.conj_conj,one_mul]
  ring

public lemma square (u : ‖w‖ < 1) (v : ‖z‖ < 1) :
    gap (w^2) (z^2) * ‖1+conj w*z‖^2 = gap w z * ((1+‖w‖^2)*(1+‖z‖^2)) := by
  have q := defect (mem_ball_zero_iff.mp (disk_square (mem_ball_zero_iff.mpr u)))
    (mem_ball_zero_iff.mp (disk_square (mem_ball_zero_iff.mpr v)))
  rw [map_pow,← mul_pow,show 1-(conj w*z)^2 = (1-conj w*z)*(1+conj w*z) by ring,
    norm_mul,mul_pow,room,room,norm_pow,norm_pow] at q
  apply mul_right_cancel₀ (pow_ne_zero 2 (norm_mobius_denom_pos u v).ne')
  have l := congrArg (· * ((1+‖w‖^2)*(1+‖z‖^2))) (defect u v)
  rw [room,room] at l
  linarith only [l,q]

public lemma expand (u : ‖w‖ < 1) (v : ‖z‖ < 1) :
    gap w z ≤ gap (w^2) (z^2) ∧
    gap (w^2) (z^2)*‖w-z‖^2 ≤ 4*(gap (w^2) (z^2)-gap w z) := by
  have y := square u v
  have t := mul_pos (by positivity : 0 < 1+‖w‖^2) (by positivity : 0 < 1+‖z‖^2)
  have j : 0 < gap (w^2) (z^2) := valid
    (mem_ball_zero_iff.mp (disk_square (mem_ball_zero_iff.mpr u)))
    (mem_ball_zero_iff.mp (disk_square (mem_ball_zero_iff.mpr v)))
  have e : gap (w^2) (z^2)*‖w-z‖^2 =
      (gap (w^2) (z^2)-gap w z) * ((1+‖w‖^2)*(1+‖z‖^2)) := by
    linear_combination gap (w^2) (z^2) * identity w z - y
  have d : gap w z ≤ gap (w^2) (z^2) := by
    apply le_of_mul_le_mul_right _ t
    linarith only [e,mul_nonneg j.le (sq_nonneg ‖w-z‖)]
  have a : (1+‖w‖^2)*(1+‖z‖^2) ≤ 4 :=
    (mul_le_mul (show 1+‖w‖^2 ≤ 2 by linarith only [pow_le_one₀ (norm_nonneg _) u.le (n:=2)])
      (show 1+‖z‖^2 ≤ 2 by linarith only [pow_le_one₀ (norm_nonneg _) v.le (n:=2)])
      (by positivity) (by norm_num)).trans (by norm_num)
  rw [e,mul_comm (4:ℝ)]
  exact ⟨d,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr d)⟩

end Flow

end
end MandelbrotArea.Periods.Surgery
