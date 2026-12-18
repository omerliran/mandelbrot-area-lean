module

public import MandelbrotArea.SurgeryBarrierCoverage
public import MandelbrotArea.ReturnProfile
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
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
# Control of repeated returns through a single attracting basin
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

/-- Schwarz-Pick at an interior fixed point controls the image of
zero under all positive iterates. -/
public lemma fixed (a : AnalyticOnNhd ℂ f Renorm.disk)
    (t : MapsTo f Renorm.disk Renorm.disk) (b : x ∈ Renorm.disk) (v : f x = x) :
    (1-‖x‖)^2 ≤ 1-‖f 0‖^2 := by
  have p := mem_ball_zero_iff.mp b
  have q := mem_ball_zero_iff.mp (t Charts.center_mem)
  have h := (a.contDiffOn isOpen_ball.uniqueDiffOn).dist_le_mul_mobius_of_mapsTo_unit_ball
    (t.mono_right ball_subset_closedBall) p (show ‖(0:ℂ)‖ < 1 by simp)
  rw [v,mobius_zero] at h
  have k : ‖1-conj x*f 0‖^2-‖x-f 0‖^2 = (1-‖x‖^2)*(1-‖f 0‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_sub,
      Complex.normSq_conj,Complex.normSq_one,one_mul,map_mul,Complex.conj_conj]
    ring
  have j := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at j
  have y := norm_sub_norm_le (1:ℂ) (conj x*f 0)
  rw [norm_one,norm_mul,RCLike.norm_conj] at y
  have l := pow_le_pow_left₀ (sub_nonneg.mpr p.le) ((sub_le_sub_left
    (mul_le_of_le_one_right (norm_nonneg x) q.le) 1).trans y) 2
  apply l.trans
  apply le_of_mul_le_mul_left _ (sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg _) p (by decide : (2:ℕ) ≠ 0)))
  linarith only [k,j]

public lemma after (a : AnalyticOnNhd ℂ f Renorm.disk)
    (t : MapsTo f Renorm.disk Renorm.disk) (b : w ∈ Renorm.disk) (v : f (w^2) = w^2)
    (l : s < 1) (k : 2*‖w‖ ≤ s*(1+‖w‖^2)) :
    1-s ≤ 1-‖f 0‖^2 := by
  have p := mem_ball_zero_iff.mp b
  have y := fixed a t (disk_square b) v
  rw [norm_pow] at y
  have m := pow_le_pow_left₀ (sub_nonneg.mpr p.le)
    (sub_le_sub_left (pow_le_of_le_one (norm_nonneg w) p.le (by decide : (2:ℕ) ≠ 0)) 1) 2
  linarith only [y,k,m,mul_nonneg (sub_nonneg.mpr l.le) (sq_nonneg ‖w‖)]

public theorem product (a : AnalyticOnNhd ℂ f Renorm.disk)
    (t : MapsTo f Renorm.disk Renorm.disk) (l : s < 1) (h : 1-s ≤ 1-‖f 0‖^2)
    (g : AnalyticOnNhd ℂ φ Renorm.disk) (u : InjOn φ Renorm.disk) :
    (1-s)^2 * ‖deriv φ (f 0)‖ * ‖deriv f 0‖ ≤ 16*‖deriv φ 0‖ := by
  have p := mem_ball_zero_iff.mp (t Charts.center_mem)
  have m := (a.contDiffOn isOpen_ball.uniqueDiffOn).norm_deriv_le_div_of_mapsTo_unit_ball
    (t.mono_right ball_subset_closedBall) (show ‖(0:ℂ)‖ < 1 by simp)
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,div_one] at m
  have y := Univalent.derivative_upper g u p
  have q := sub_pos.mpr p
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr l.le) h 2)
    y (norm_nonneg _) (sq_nonneg _)) m (norm_nonneg _) (by positivity)).trans ?_
  rw [show 1-‖f 0‖^2 = (1-‖f 0‖)*(1+‖f 0‖) by ring]
  have v := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖f 0‖)
      (show 1+‖f 0‖ ≤ 2 by linarith) 4) (norm_nonneg (deriv φ 0))
  field_simp
  linarith only [v]

end Circuit

end
end MandelbrotArea.Periods.Surgery
