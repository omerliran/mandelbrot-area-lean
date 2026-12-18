module

public import MandelbrotArea.SurgeryFlowSquare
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
# A lower bound for intermediate points under squaring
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


public lemma pick (a : AnalyticOnNhd ℂ f Renorm.disk) (m : MapsTo f Renorm.disk Renorm.disk)
    (u : ‖w‖ < 1) (v : ‖z‖ < 1) : ‖mobius (f w) (f z)‖ ≤ ‖mobius w z‖ := by
  have p := mem_ball_zero_iff.mp (m (mem_ball_zero_iff.mpr u))
  have q := mem_ball_zero_iff.mp (m (mem_ball_zero_iff.mpr v))
  have t := (a.contDiffOn isOpen_ball.uniqueDiffOn).dist_le_mul_mobius_of_mapsTo_unit_ball
    (m.mono_right ball_subset_closedBall) u v
  rw [mobius_def (f w),norm_div,div_le_iff₀' (norm_mobius_denom_pos p q)]
  exact t

public lemma gap_mono (e : ‖mobius w z‖ ≤ ‖mobius x y‖) : gap x y ≤ gap w z :=
  sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) e 2) _

public lemma radial (u : ‖w‖ < 1) (v : ‖z‖ < 1) :
    ‖w‖-‖z‖ ≤ ‖mobius w z‖*(1-‖w‖*‖z‖) := by
  have h : 0 < 1-‖w‖*‖z‖ := sub_pos.mpr
    ((mul_le_of_le_one_left (norm_nonneg _) u.le).trans_lt v)
  have t : 1-‖w‖*‖z‖ ≤ ‖1-conj w*z‖ := by
    have q := norm_sub_norm_le 1 (conj w*z)
    rwa [norm_one,norm_mul,RCLike.norm_conj] at q
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le t 2) (valid u v).le
  rw [defect u v,gap,room,room,room] at d
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [d]

public lemma lower (u : ‖w‖ < 1) (v : ‖z‖ < 1)
    (t : ‖mobius w z‖ ≤ ‖w‖^2) : ‖w‖ ≤ 3*‖z‖ := by
  have h : 0 < 1-‖w‖*‖z‖ := sub_pos.mpr
    ((mul_le_of_le_one_left (norm_nonneg _) u.le).trans_lt v)
  have d : ‖w‖ ≤ (1+‖w‖+‖w‖^2)*‖z‖ := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr u)
    linarith only [radial u v,mul_le_mul_of_nonneg_right t h.le]
  exact d.trans (mul_le_mul_of_nonneg_right
    (by linarith only [u,pow_le_one₀ (norm_nonneg _) u.le (n:=2)]) (norm_nonneg z))

end Flow

end
end MandelbrotArea.Periods.Surgery
