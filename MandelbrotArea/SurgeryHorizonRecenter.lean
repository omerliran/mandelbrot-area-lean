module

public import MandelbrotArea.SurgeryHorizonOmission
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
# Shrunken conformal coordinates at an arbitrary mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


public lemma room (u : ‖a‖ < 1) (v : ‖z‖ < 1) :
    (1-‖a‖)*(1-‖z‖) ≤ 8*(1-‖mobius a z‖) := by
  have d := NeutralCycle.Pick.defect a z
  have h : ‖conj a*z-1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,RCLike.norm_conj,norm_one]
    linarith only [u,mul_le_of_le_one_right (norm_nonneg a) v.le]
  have e : 0 < ‖conj a*z-1‖ :=
    (norm_nonneg _).trans_lt (NeutralCycle.Pick.interior u v)
  have l := norm_mobius_lt_one u v
  have j : (1-‖mobius a z‖^2)*‖conj a*z-1‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    rw [mobius_def,norm_div,norm_sub_rev a z,norm_sub_rev (1:ℂ),div_pow,
      sub_mul,div_mul_cancel₀ _ (pow_ne_zero 2 e.ne')]
    linarith only [d]
  have y := mul_le_mul (Fringe.defect u).1 (Fringe.defect v).1
    (sub_nonneg.mpr v.le) ((sub_nonneg.mpr u.le).trans (Fringe.defect u).1)
  rw [← j] at y
  exact y.trans ((mul_le_mul (Fringe.defect l).2
    (pow_le_pow_left₀ e.le h 2) (sq_nonneg _) (by positivity)).trans_eq (by ring))

public theorem recenter (u : ‖a‖ < 1) (p : 0 < r) (l : r < 1) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Renorm.disk ∧ MapsTo g Renorm.disk Renorm.disk ∧
      g 0 = a ∧ ‖deriv g 0‖ = (1-‖a‖^2)*r ∧
      ∀ z ∈ Renorm.disk, (1-‖a‖)*(1-r) ≤ 8*(1-‖g z‖) := by
  let t := fun z : ℂ ↦ (r:ℂ)*z
  have e (z) (b : z ∈ Renorm.disk) : ‖t z‖ < r := by
    rw [show t z = _ from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp b)
  have d (z) := (hasDerivAt_id' (𝕜:=ℂ) z).const_mul (r:ℂ)
  have b : AnalyticOnNhd ℂ t Renorm.disk := fun _ _ ↦ analyticAt_const.mul analyticAt_id
  have k : AnalyticOnNhd ℂ (mobius a) Renorm.disk := fun _ hz ↦
    (contDiffAt_mobius (n:=⊤) u (mem_ball_zero_iff.mp hz)).analyticAt
  have m : MapsTo t Renorm.disk Renorm.disk := fun z hz ↦
    mem_ball_zero_iff.mpr ((e _ hz).trans l)
  have o : t 0 = 0 := mul_zero _
  refine ⟨mobius a ∘ t,fun _ y ↦ (k _ (m y)).comp (b _ y),(mapsTo_mobius u).comp m,
    by rw [comp_apply,o,mobius_zero],?_,fun z hz ↦ ?_⟩
  · rw [deriv_comp _ (k _ (m Charts.center_mem)).differentiableAt
      (b _ Charts.center_mem).differentiableAt,o,deriv_mobius_zero u]
    change ‖_ * deriv (fun z : ℂ ↦ (r:ℂ)*z) 0‖ = _
    rw [(d 0).deriv,mul_one,norm_mul,← Complex.ofReal_pow,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonpos
        (sub_nonpos.mpr (pow_le_one₀ (norm_nonneg _) u.le)),neg_sub,
      Complex.norm_real,Real.norm_of_nonneg p.le]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (e z hz).le 1)
    (sub_nonneg.mpr u.le)).trans (room u ((e z hz).trans l))

end Horizon

end
end MandelbrotArea.Periods.Surgery
