module

public import MandelbrotArea.SurgeryEcho
public import MandelbrotArea.DiskPairs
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
# Pseudohyperbolic separation in a return disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}


public lemma unit_sum (a : x ∈ Renorm.disk) (b : y ∈ Renorm.disk) :
    ‖mobius x y‖ ≤ ‖x‖+‖y‖ := by
  have p := mem_ball_zero_iff.mp a
  have q := mem_ball_zero_iff.mp b
  have k : ‖1-conj x*y‖^2-‖x-y‖^2 = (1-‖x‖^2)*(1-‖y‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_sub,
      Complex.normSq_conj,Complex.normSq_one,one_mul,map_mul,Complex.conj_conj]
    ring
  let A := ‖x‖+‖y‖
  let B := 1+‖x‖*‖y‖
  have h : ‖x-y‖^2 ≤ A^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  have i : ‖x-y‖^2 ≤ ‖1-conj x*y‖^2 := sub_nonneg.mp (k ▸
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) p.le))
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) q.le)))
  have t : ‖1-conj x*y‖^2-‖x-y‖^2 = B^2-A^2 := by
    rw [k]
    unfold A B
    ring
  have l := mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr h)
  have v : 1 ≤ B^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rw [mobius_def,norm_div,div_le_iff₀ (norm_mobius_denom_pos p q)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  change ‖x-y‖^2 ≤ A^2 * _
  have e := mul_le_mul_of_nonneg_left v (sq_nonneg ‖x-y‖)
  linarith only [l,e,congrArg (fun a ↦ ‖x-y‖^2*a) t]

public lemma disk_gap (a : AnalyticOnNhd ℂ f Renorm.disk)
    (m : MapsTo f Renorm.disk Renorm.disk) (v : f x = 0)
    (p : x ∈ Renorm.disk) (q : y ∈ Renorm.disk) :
    ‖f y‖ ≤ ‖x‖+‖y‖ := by
  have h := (a.contDiffOn isOpen_ball.uniqueDiffOn).dist_le_mul_mobius_of_mapsTo_unit_ball
    (m.mono_right ball_subset_closedBall) (mem_ball_zero_iff.mp p) (mem_ball_zero_iff.mp q)
  simpa [v] using h.trans (show _ ≤ ‖x‖+‖y‖ by simpa [v] using unit_sum p q)

end Induced

end
end MandelbrotArea.Periods.Surgery
