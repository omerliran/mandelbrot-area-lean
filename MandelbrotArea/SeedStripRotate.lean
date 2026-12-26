module

public import MandelbrotArea.SeedStripBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith

/-!
# Prescribing a rotation near the origin

Taper the angle to zero in an annulus inside the given open set.
The map preserves radii, so negating the angle gives its inverse.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {U : Set ℂ} {a : ℂ}

private def radialTurn (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((θ ‖z‖ : ℂ) * Complex.I) * z

private lemma undoTurn (θ : ℝ → ℝ) (z : ℂ) :
    radialTurn (-θ) (radialTurn θ z) = z := by
  have n : ‖radialTurn θ z‖ = ‖z‖ := by
    rw [radialTurn,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  rw [radialTurn,n,radialTurn,← mul_assoc,Pi.neg_apply,Complex.ofReal_neg,neg_mul,
    ← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

private def turnHomeomorph (θ : ℝ → ℝ) (h : Continuous θ) : ℂ ≃ₜ ℂ where
  toFun := radialTurn θ
  invFun := radialTurn (-θ)
  left_inv := undoTurn θ
  right_inv z := by simpa only [neg_neg] using undoTurn (-θ) z
  continuous_toFun := by unfold radialTurn; fun_prop
  continuous_invFun := by unfold radialTurn; fun_prop

public theorem germ_turn (o : IsOpen U) (v : (0:ℂ) ∈ U) (d : ‖a‖ = 1) :
    ∃ T : ℂ ≃ₜ ℂ, EqOn T id Uᶜ ∧ ∀ᶠ y in 𝓝 (0:ℂ), T y = a*y := by
  obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o 0 v
  let θ (t : ℝ) := a.arg * (min (r/2) (max 0 (r-t)) / (r/2))
  have c : Continuous θ := by unfold θ; fun_prop
  have q := half_pos p
  refine ⟨turnHomeomorph θ c,?_,?_⟩
  · intro z hz
    have e : r ≤ ‖z‖ := le_of_not_gt fun l => hz (s (mem_ball_zero_iff.mpr l))
    change radialTurn θ z = z
    simp [radialTurn,θ,max_eq_left (sub_nonpos.mpr e),min_eq_right q.le]
  filter_upwards [ball_mem_nhds (0:ℂ) q] with y hy
  have e : r/2 ≤ max 0 (r-‖y‖) :=
    le_max_of_le_right (by linarith only [mem_ball_zero_iff.mp hy])
  have eq : θ ‖y‖ = a.arg := by
    unfold θ
    rw [min_eq_left e,div_self q.ne',mul_one]
  have angle := Complex.norm_mul_exp_arg_mul_I a
  rw [d,Complex.ofReal_one,one_mul] at angle
  change radialTurn θ y = a*y
  rw [radialTurn,eq,angle]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
