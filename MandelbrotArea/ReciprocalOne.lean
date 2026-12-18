module

public import MandelbrotArea.ReciprocalDisk
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The constant and linear terms of the reciprocal disk
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

public lemma slope_deriv (a : AnalyticAt ℂ f 0) :
    deriv (dslope f 0) 0 = deriv (deriv f) 0 / 2 := by
  obtain ⟨p,h⟩ := a
  simp [h.has_fpower_series_dslope_fslope.deriv,FormalMultilinearSeries.fslope,
    h.coeff_eq_iteratedDeriv_div,iteratedDeriv_eq_iterate]

namespace Sheet
variable (s : Sheet f)
include s

public lemma lin : first f = -(deriv (deriv f) 0 / deriv f 0) / 2 := by
  have v : dslope f 0 0 ≠ 0 := s.slope_ne Charts.center_mem
  have h := (s.analytic 0 Charts.center_mem).dslope (c:=(0:ℂ))
  have d := (h.differentiableAt.hasDerivAt.inv v).const_mul (deriv f 0)
  have a : ratio f = fun z ↦ deriv f 0 * (dslope f 0)⁻¹ z :=
    funext fun z ↦ div_eq_mul_inv _ _
  have u := s.regular
  rw [first,a,d.deriv,slope_deriv (s.analytic _ Charts.center_mem),dslope_same]
  field_simp

public lemma norm_first : ‖first f‖ ≤ 2 := by
  have d := Univalent.bieberbach_ratio s.analytic s.inj
  rw [s.lin,norm_div,norm_neg,Complex.norm_two]
  linarith

public lemma difference (p : z ∈ disk) : ratio f z * (f z - f 0) = z * deriv f 0 := by
  have h : z * dslope f 0 z = f z - f 0 := by simpa using sub_smul_dslope f 0 z
  rw [← h,ratio]
  have k := s.slope_ne p
  field_simp

public lemma step (t : Sheet (quad a ∘ f)) (u : f 0 ≠ 0) (p : z ∈ disk) :
    ratio (quad a ∘ f) z * (ratio f z + deriv f 0 / (2*f 0) * z) =
      ratio f z * ratio f z := by
  by_cases e : z = 0
  · simp [e,t.one,s.one]
  have y := t.difference p
  have x := s.difference p
  have wa : f z - f 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ e (s.inj p Charts.center_mem h)
  have b := s.regular
  rw [deriv_comp _ (quad_deriv _ _).differentiableAt
    (s.analytic 0 Charts.center_mem).differentiableAt,(quad_deriv a _).deriv] at y
  simp only [comp_apply,quad,add_sub_add_right_eq_sub] at y
  have m : ratio (quad a ∘ f) z * (f z + f 0) = 2*f 0 * ratio f z := by
    apply mul_right_cancel₀ wa
    linear_combination y - 2*f 0*x
  rw [show deriv f 0 / (2*f 0)*z = ratio f z*(f z-f 0)/(2*f 0) by rw [x]; ring]
  field_simp
  linear_combination ratio f z * m

end Sheet

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
