module

public import MandelbrotArea.OmittedGrowth
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Recovering a large disk from near equality in Schwarz's lemma
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {R : ℝ}
open Univalent

/-- A rotated Koebe function normalized to have derivative one at the origin. -/
@[expose] public def slit (u z : ℂ) := z / (1 + u*z)^2

public lemma slit_ne (h : ‖a*z‖ < 1) : 1 + a*z ≠ 0 := by
  intro q
  have b : a*z = -1 := by linear_combination q
  simp [b] at h

public lemma slit_inj (e : ‖a*z‖ < 1) (d : ‖a*w‖ < 1) (q : slit a z = slit a w) :
    z = w := by
  have t := (div_eq_div_iff (pow_ne_zero 2 (slit_ne e)) (pow_ne_zero 2 (slit_ne d))).mp q
  have h : 1 - (a*z)*(a*w) ≠ 0 := by
    intro g
    have j : ‖(a*z)*(a*w)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) d.le).trans_lt e
    rw [← sub_eq_zero.mp g,norm_one] at j
    exact lt_irrefl _ j
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z-w)*(1-(a*z)*(a*w))=0 by linear_combination t)).resolve_right h

public lemma slit_sheet (b : Sheet F) (h : ∀ z ∈ ball (0:ℂ) 1, ‖a*F z‖ < 1) :
    Sheet (slit a ∘ F) := by
  refine ⟨fun z m ↦ ?_,fun z m w n q ↦ b.inj m n (slit_inj (h _ m) (h _ n) q)⟩
  exact (b.ana _ m).div ((analyticAt_const.add (analyticAt_const.mul
    (b.ana _ m))).pow 2) (pow_ne_zero _ (slit_ne (h _ m)))

public lemma slit_slope (a : ℂ) : HasDerivAt (slit a) 1 0 := by
  have t := (hasDerivAt_id' (0:ℂ)).div
    ((((hasDerivAt_id' (0:ℂ)).const_mul a).const_add 1).pow 2) (by norm_num)
  unfold slit
  simpa [Pi.div_def, Pi.pow_def] using t

/-- Koebe's quarter theorem after sending the omitted point to the
short ray of the normalized Koebe map. This gives the sharp slit bound. -/
public theorem omitted (p : 0 < R) (b : Sheet F) (e : F 0 = 0)
    (w : MapsTo F (ball 0 1) (ball 0 R))
    (s : ‖z‖ < R) (d : z ∉ F '' ball 0 1) :
    ‖deriv F 0‖ * (1 + ‖z‖ / R)^2 ≤ 4*‖z‖ := by
  have m : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have nz : z ≠ 0 := fun v ↦ d ⟨0,m,e.trans v.symm⟩
  let a := ((‖z‖/R : ℝ) : ℂ) / z
  have h : ‖a‖ = 1/R := by
    unfold a
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have := norm_ne_zero_iff.mpr nz
    field_simp
  have t (y : ℂ) (q : ‖y‖ < R) : ‖a*y‖ < 1 := by
    rw [norm_mul,h,one_div,inv_mul_lt_iff₀ p,mul_one]
    exact q
  have H := fun y u ↦ t _ (mem_ball_zero_iff.mp (w (x:=y) u))
  have k := slit_sheet b H
  have u : slit a z ∉ (slit a ∘ F) '' ball 0 1 := by
    rintro ⟨y,g,x⟩
    exact d ⟨y,g,slit_inj (H _ g) (t _ s) x⟩
  have v := k.quarter u
  have Y : HasDerivAt (slit a) 1 (F 0) := e.symm ▸ slit_slope a
  have j := (Y.comp 0 (b.ana _ m).differentiableAt.hasDerivAt).deriv
  rw [j,one_mul,comp_apply,e,show slit a 0=0 by simp [slit],dist_zero_left,slit,
    norm_div,norm_pow,show a*z= ((‖z‖/R : ℝ):ℂ) by exact div_mul_cancel₀ _ nz,
    ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg
    (by positivity)] at v
  rw [← mul_div_assoc] at v
  exact (le_div_iff₀ (by positivity)).mp v

public theorem omitted_loss (p : 0 < R) (b : Sheet F) (e : F 0 = 0)
    (w : MapsTo F (ball 0 1) (ball 0 R))
    (s : ‖z‖ < R) (d : z ∉ F '' ball 0 1) :
    (R-‖z‖)^2 ≤ 4*R*(R-‖deriv F 0‖) := by
  have y := omitted p b e w s d
  field_simp at y
  have r : 0 ≤ R-‖deriv F 0‖ := by
    have q : MapsTo F (ball 0 1) (closedBall (F 0) R) := by
      rw [e]
      exact w.mono_right ball_subset_closedBall
    have t := Complex.norm_deriv_le_div_of_mapsTo_ball b.ana.differentiableOn q one_pos
    simpa [sub_nonneg] using t
  have m : (R+‖z‖)^2 ≤ (2*R)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  apply le_of_mul_le_mul_left _ p
  linarith only [y,mul_le_mul_of_nonneg_right m r]

end
end MandelbrotArea.Periods.Distortion
