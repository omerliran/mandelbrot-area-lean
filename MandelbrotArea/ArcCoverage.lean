module

public import MandelbrotArea.MultiplierArc
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A logarithmic criterion for coverage

Periods can grow exponentially and radii of analytic continuation can
decrease exponentially in the index of the chosen components. No
exterior injectivity is required.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

variable {c : ℂ} {K : ℝ}

public theorem ample_of_area (U : ℕ → ↑components) (i : Injective U) (k : 0 < K)
    (h : ∀ j, dist c (central (U j)).val^2 * π ≤ K*((j:ℝ)+1)*volume.real (U j).val) :
    Ample c := by
  classical
  refine ⟨K,k,Eventually.of_forall fun n ↦ ⟨(Finset.range n).image U,
    by rw [Finset.card_image_of_injective _ i,Finset.card_range],?_⟩⟩
  intro V m
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
  exact (h j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show j+1 ≤ n from Finset.mem_range.mp hj)) k.le) measureReal_nonneg)

namespace Arc

public lemma cost_eq {q : ℕ} (p : 0 < q) {d : ℝ} (t : 0 < d) :
    cost q d = 1+Real.log 40 + Real.log q - Real.log d := by
  rw [cost,Access.price,Real.log_div t.ne' (by norm_num)]
  push_cast
  rw [show (2:ℝ)*(5*q) = 10*q by ring,Real.log_mul (by norm_num) (by positivity),
    show (40:ℝ) = 10*4 by norm_num,Real.log_mul (by norm_num : (10:ℝ) ≠ 0) (by norm_num)]
  ring

public lemma linear (q : ℕ) (p : 0 < q) (j : ℕ)
    {d : ℝ} (a : (q:ℝ) ≤ Real.exp (K*(j+1)))
    (b : Real.exp (-(K*(j+1))) ≤ d) :
    cost q d ≤ (40+2*K)*(j+1) := by
  have t := (Real.exp_pos _).trans_le b
  rw [cost_eq p t]
  have r := Real.log_le_log (Real.exp_pos _) b
  rw [Real.log_exp] at r
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 40),
    (Real.log_le_iff_le_exp (by positivity)).mpr a,show (0:ℝ) ≤ j by positivity]

public theorem coverage (U : ℕ → ↑components) (i : Injective U) (k : 0 < K)
    (h : ∀ j : ℕ, ∃ b d F w, Arc (U j) b d F ∧
      (period (U j):ℝ) ≤ Real.exp (K*(j+1)) ∧ Real.exp (-(K*(j+1))) ≤ d ∧
      dist w b ≤ d/(40*period (U j)) ∧ F w = c) :
    Ample c := by
  apply ample_of_area U i (by positivity : 0 < 16*(40+2*K))
  intro j
  obtain ⟨b,d,F,w,m,a,l,s,e⟩ := h j
  rw [← e,mul_assoc (16:ℝ) (40+2*K)]
  exact (m.reaches s).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (linear _ (period_pos _) j a l) (by norm_num)) measureReal_nonneg)

end Arc

end
end MandelbrotArea.Periods
