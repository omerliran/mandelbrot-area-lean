module

public import MandelbrotArea.SurgeryConeAdvance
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
# Two parameters on the same side of the center of a disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Parabola

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
open Cone

variable {H G : ↑components} {T D d α β u : ℝ}

public lemma real_mobius (p : 0 ≤ α) (l : α ≤ β) (v : β < 1) :
    ‖mobius (α:ℂ) β‖ = (β-α)/(1-α*β) := by
  have q := p.trans l
  have k : 0 ≤ 1-α*β :=
    sub_nonneg.mpr ((mul_le_of_le_one_left q (l.trans v.le)).trans v.le)
  rw [mobius_def,norm_div,Complex.conj_ofReal,← Complex.ofReal_sub,
    ← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg k]
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]

public theorem pick (a : AnalyticOnNhd ℂ f Renorm.disk) (m : MapsTo f Renorm.disk Renorm.disk)
    (p : 0 ≤ α) (l : α ≤ β) (v : β < 1) :
    (1+α)*(1-β)*(1-‖f β‖) ≤ (1-α)*(1+β)*(1-‖f α‖) := by
  have q := p.trans l
  have e : ‖(α:ℂ)‖ < 1 := by rw [Complex.norm_real,Real.norm_of_nonneg p]; exact l.trans_lt v
  have h : ‖(β:ℂ)‖ < 1 := by rw [Complex.norm_real,Real.norm_of_nonneg q]; exact v
  have x := mem_ball_zero_iff.mp (m (mem_ball_zero_iff.mpr e))
  have y := mem_ball_zero_iff.mp (m (mem_ball_zero_iff.mpr h))
  have t := Flow.pick a m e h
  rw [real_mobius p l v] at t
  have b := sub_nonneg.mpr ((mul_le_of_le_one_left (norm_nonneg _) x.le).trans y.le)
  have r := (Flow.radial x y).trans (mul_le_mul_of_nonneg_right t b)
  have k : 0 < 1-α*β := sub_pos.mpr ((mul_le_of_le_one_left q (l.trans v.le)).trans_lt v)
  rw [div_mul_eq_mul_div,le_div_iff₀ k] at r
  linarith only [r,mul_nonneg (sub_nonneg.mpr l)
    (mul_nonneg (sub_nonneg.mpr x.le) (sub_nonneg.mpr y.le))]

end Parabola

end
end MandelbrotArea.Periods.Surgery
