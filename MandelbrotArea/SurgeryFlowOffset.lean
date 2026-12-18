module

public import MandelbrotArea.SurgeryFlowMetric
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
# Finite Schwarz-Pick bounds in a disk centered at zero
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


public lemma denominator (p : ‖w‖ ≤ 1) (z : ℂ) :
    ‖1-conj w*z‖ ≤ 1-‖w‖^2+‖w-z‖ := by
  have d := norm_add_le (1-conj w*w) (conj w*(w-z))
  rw [show 1-conj w*w + conj w*(w-z) = 1-conj w*z by ring,
    norm_mul,RCLike.norm_conj,Complex.conj_mul',← Complex.ofReal_one,← Complex.ofReal_pow,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg w) p)),Complex.ofReal_one] at d
  linarith only [d,mul_le_of_le_one_left (norm_nonneg (w-z)) p]

public lemma offset (a : AnalyticOnNhd ℂ f Renorm.disk)
    (m : MapsTo f Renorm.disk (closedBall 0 1)) (t : ‖z‖ < 1) :
    (1-‖z‖)*(1-‖f z‖) ≤ 2*(1-‖f 0‖) := by
  have d := (a.contDiffOn isOpen_ball.uniqueDiffOn).dist_le_mul_mobius_of_mapsTo_unit_ball
    m (show ‖(0:ℂ)‖ < 1 by simp) t
  have v : ‖mobius 0 z‖ = ‖z‖ := by simp [mobius_def]
  rw [v] at d
  have y := mem_closedBall_zero_iff.mp (m Charts.center_mem)
  have u := mul_le_mul_of_nonneg_right (denominator y (f z)) (norm_nonneg z)
  have h := mul_le_mul_of_nonneg_left (norm_sub_norm_le (f 0) (f z)) (sub_nonneg.mpr t.le)
  linarith only [d,u,h,mul_nonneg (norm_nonneg z) (sq_nonneg (1-‖f 0‖)),
    mul_nonneg (sub_nonneg.mpr t.le) (sub_nonneg.mpr y)]

public lemma slope (a : AnalyticOnNhd ℂ f Renorm.disk)
    (m : MapsTo f Renorm.disk Renorm.disk) (h : f 0 = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Renorm.disk ∧ MapsTo g Renorm.disk (closedBall 0 1)
      ∧ g 0 = deriv f 0 ∧ ∀ z, z*g z = f z := by
  have u : MapsTo f Renorm.disk (closedBall (f 0) 1) := by
    rw [h]
    exact m.mono_right ball_subset_closedBall
  refine ⟨dslope f 0,fun _ b ↦ (a _ b).dslope,fun _ b ↦ ?_,dslope_same _ _,fun z ↦ ?_⟩
  · apply mem_closedBall_zero_iff.mpr
    simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball a.differentiableOn u b
  simpa only [smul_eq_mul,sub_zero,h] using sub_smul_dslope f 0 z

end Flow

end
end MandelbrotArea.Periods.Surgery
