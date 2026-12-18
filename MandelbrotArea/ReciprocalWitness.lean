module

public import MandelbrotArea.ReciprocalError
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
# Finding a component from a finite complex sequence
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits Rigidity
open scoped ComplexConjugate

@[expose] public def phase (a : ℂ) (i : ℕ) := conj (coeff a i) / coeff a i

public lemma phase_undo (a : ℂ) (i : ℕ) :
    coeff a i^2 * phase a i = (↑(‖coeff a i‖^2):ℂ) := by
  unfold phase
  by_cases p : coeff a i = 0
  · simp [p]
  rw [sq,mul_assoc,mul_div_cancel₀ _ p,Complex.mul_conj,Complex.normSq_eq_norm_sq]

public theorem center_squares (h : FirstHit a n) :
    (∑ i ∈ Finset.range n, ‖coeff a i‖^2) ≤
      2*‖dyn a n‖^4 * variation (phase a) n := by
  have w := variation_two h (phase a)
  simp_rw [phase_undo] at w
  rwa [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at w

public theorem fourth_power (h : FirstHit a n)
    (b : (∑ i ∈ Finset.range n, ‖coeff a i‖^2) ≤ A*‖dyn a n‖^4) :
    ‖term a c z n‖^2 ≤ A * ∑ i ∈ Finset.range n, ‖sqDisplacement a c z n i‖^2 := by
  let I := Finset.range n
  let X := sqDisplacement a c z n
  let f := fun i ↦ ‖coeff a i‖
  let g := fun i ↦ ‖X i‖
  have v : ‖∑ i ∈ I, coeff a i*X i‖ ≤ ∑ i ∈ I, f i*g i := by
    simp only [f,g,← norm_mul]
    exact norm_sum_le _ _
  have y := (pow_le_pow_left₀ (norm_nonneg _) v 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq I f g).trans
      (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have d := norm_pos_iff.mpr h.regular
  rw [term,norm_div,norm_pow,div_pow,div_le_iff₀ (by positivity),← pow_mul]
  change _ ≤ (A * ∑ i ∈ I, g i^2) * ‖dyn a n‖^(2*2)
  rw [mul_right_comm]
  exact y

public theorem real_fourth {t : ℝ} (h : FirstHit t n) (c z : ℂ) :
    ‖term t c z n‖^2 ≤ 2 * ∑ i ∈ Finset.range n, ‖sqDisplacement t c z n i‖^2 := by
  apply fourth_power h
  rw [← real_moment]
  exact (center_prefix h le_rfl).2

@[expose] public def ends (a c z : ℂ) (n : ℕ) :=
  ‖dyn a n‖*‖stateAt c z n‖ + ‖dyn a n‖^2 * ‖z-c‖

public theorem score (h : FirstHit a n) (b : ends a c z n + ‖term a c z n‖ ≤ R) :
    ∃ G : ↑components, period G = n+1 ∧ (central G).val = a ∧
      Periods.score c G ≤ (2*R)^2 := by
  obtain ⟨G,l,u,v⟩ := Schottky.root_index h.hit h.earlier
  refine ⟨G,l,u,?_⟩
  rw [Periods.score,u,v,dist_eq_norm,← norm_mul,displacement_formula (z:=z) h,
    norm_mul,Complex.norm_two]
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_sub_le _ _).trans (le_trans (add_le_add_left (norm_add_le _ _) _) ?_)
  rwa [norm_mul,norm_mul,norm_pow,norm_sub_rev c z]

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
