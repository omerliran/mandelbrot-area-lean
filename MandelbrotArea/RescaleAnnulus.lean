module

public import MandelbrotArea.RescaleStep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A logarithmic annulus free of all remaining earlier preimages
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

public lemma annulus_log (b : 1 ≤ B) (p : x ≠ 0)
    (s : ‖x‖^2 ≤ B*‖y‖) (t : ‖y‖ ≤ B*‖x‖^2) :
    ∃ u : ℂ, 2*‖u‖ ≤ Real.log B + π ∧ (x*Complex.exp u)^2 = y := by
  have a := zero_lt_one.trans_le b
  have v := norm_pos_iff.mpr p
  have w : 0 < ‖y‖ := pos_of_mul_pos_right ((by positivity : 0 < ‖x‖^2).trans_le s) a.le
  let z := y / x^2
  have h : z ≠ 0 := div_ne_zero (norm_pos_iff.mp w) (pow_ne_zero _ p)
  have r : |Real.log ‖z‖| ≤ Real.log B := by
    have d : ‖z‖ = ‖y‖ / ‖x‖^2 := by unfold z; rw [norm_div,norm_pow]
    refine abs_le.mpr ⟨?_,Real.log_le_log (norm_pos_iff.mpr h) ?_⟩
    · rw [← Real.log_inv]
      apply Real.log_le_log (by positivity)
      rw [d,le_div_iff₀ (by positivity),inv_mul_le_iff₀ a]; exact s
    rw [d,div_le_iff₀ (by positivity)]; exact t
  refine ⟨Complex.log z/2,?_,?_⟩
  · rw [norm_div,Complex.norm_two,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.log_re,Complex.log_im]
    exact add_le_add r (Complex.abs_arg_le_pi _)
  rw [mul_pow,sq (Complex.exp _),← Complex.exp_add,add_halves,Complex.exp_log h]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 p)

namespace Window
variable (h : Window c n w v L R ε)
include h

public lemma annulus (l : i < n) (b : 1 ≤ B) (e : 2*ε ≤ slope L i)
    (k : 2*(Real.log B + π) < R*slope L i)
    (s : ‖(quad c)^[i] w‖^2 ≤ B*dist y c) (t : dist y c ≤ B*‖(quad c)^[i] w‖^2) :
    ∃ z ∈ ball 0 R, (quad c)^[i+1] (w+v*z) = y := by
  rw [dist_eq_norm] at s t
  obtain ⟨u,d,g⟩ := annulus_log b (h.free _ l) s t
  obtain ⟨z,m,p⟩ := h.lift (t:=u) l e (by linarith only [k,d])
  exact ⟨z,m,by rw [iterate_succ_apply',h.repr _ l z m,p,quad,g,sub_add_cancel]⟩

public lemma annulus_free (l : i < n) (b : 1 ≤ B) (e : 2*ε ≤ slope L i)
    (k : 2*(Real.log B + π) < R*slope L i)
    (s : ‖(quad c)^[i] w‖^2 ≤ B*dist y c) (t : dist y c ≤ B*‖(quad c)^[i] w‖^2)
    (a : i+1+q < n) : (quad c)^[q] y ≠ 0 := by
  obtain ⟨z,m,rfl⟩ := h.annulus l b e k s t
  rw [← iterate_add_apply,Nat.add_comm,h.repr _ a z m]
  exact mul_ne_zero (h.free _ a) (Complex.exp_ne_zero _)

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
