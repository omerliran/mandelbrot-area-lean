module

public import MandelbrotArea.SurgeryFlowOffset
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
# Propagation of nearly maximal hyperbolic derivative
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


public lemma strength (a : AnalyticOnNhd ℂ f Renorm.disk)
    (m : MapsTo f Renorm.disk Renorm.disk) (h : f 0 = 0) (t : ‖z‖ < 1) :
    (1-‖z‖)^2 * (1-gain f z) ≤ 8*(1-‖deriv f 0‖) := by
  obtain ⟨g,b,v,e,u⟩ := slope a m h
  have q := mem_ball_zero_iff.mpr t
  have k := mem_closedBall_zero_iff.mp (v q)
  have l := mem_ball_zero_iff.mp (m q)
  have w : deriv f z = g z + z * deriv g z := by
    have j : f = fun x ↦ x*g x := (funext u).symm
    rw [j,((hasDerivAt_id' z).fun_mul (b _ q).differentiableAt.hasDerivAt).deriv,one_mul]
  have i := norm_sub_norm_le (g z) (-(z*deriv g z))
  rw [sub_neg_eq_add,← w,norm_neg,norm_mul] at i
  have d := (b.contDiffOn isOpen_ball.uniqueDiffOn).norm_deriv_le_div_of_mapsTo_unit_ball v t
  rw [le_div_iff₀ (show 0 < 1-‖z‖^2 from positive t)] at d
  have r : ‖f z‖ = ‖z‖ * ‖g z‖ := by rw [← u,norm_mul]
  have c : room (f z) - room z * ‖deriv f z‖ ≤ 4*(1-‖g z‖) := by
    have v : (1+‖z‖)*(1+‖z‖*‖g z‖) ≤ 4 :=
      (mul_le_mul (show 1+‖z‖ ≤ 2 by linarith only [t])
        (show 1+‖z‖*‖g z‖ ≤ 2 by
          linarith only [l,r]) (by positivity) (by norm_num)).trans (by norm_num)
    rw [room,room,r]
    linarith only [mul_le_mul_of_nonneg_right v (sub_nonneg.mpr k),
      mul_le_mul_of_nonneg_left i (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) t.le (n:=2))),
      mul_le_mul_of_nonneg_left d (norm_nonneg z)]
  have y : (1-‖z‖)*(1-gain f z) ≤ 4*(1-‖g z‖) := by
    have j : 1-‖z‖ ≤ room (f z) := (sub_le_sub_left
      (r.le.trans (mul_le_of_le_one_right (norm_nonneg z) k)) _).trans (Fringe.defect l).1
    apply le_of_mul_le_mul_right _ (positive l)
    rw [mul_assoc,sub_mul 1 (gain f z),gain,div_mul_cancel₀ _ (positive l).ne',one_mul]
    exact (mul_le_mul_of_nonneg_left c (sub_nonneg.mpr t.le)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left j (mul_nonneg (by norm_num) (sub_nonneg.mpr k)))
  have o := offset b v t
  rw [e] at o
  linarith only [o,mul_le_mul_of_nonneg_left y (sub_nonneg.mpr t.le)]

end Flow

end
end MandelbrotArea.Periods.Surgery
