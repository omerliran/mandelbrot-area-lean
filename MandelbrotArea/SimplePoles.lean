module

public import MandelbrotArea.NeutralPoles
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Simple poles on a cycle of exact period

Use the same exterior cost as for a double pole. Clearing denominators
then detects the one residue at the marked point.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {q : ℕ} {c p : ℂ} {b : ℕ → ℂ}

@[expose] public def simple (q : ℕ) (x b : ℕ → ℂ) (z : ℂ) :=
  ∑ i ∈ Finset.range q, b i / (z-x i)

public lemma simple_controlled (q : ℕ) (x b : ℕ → ℂ) :
    Controlled q x b (simple q x b) := by
  intro δ t z p l a e
  have v := zero_lt_one.trans_le a
  have k := div_pos p v
  have m : δ/t ≤ 1 := div_le_one_of_le₀ (l.trans a) v.le
  rw [simple,constant,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have s := e i (Finset.mem_range.mp hi)
  rw [dist_eq_norm] at s
  rw [norm_div]
  have j : (δ/t)^2 ≤ ‖z-x i‖ := le_trans (by nlinarith) s
  refine (div_le_div_of_nonneg_left (norm_nonneg (b i)) (sq_pos_of_pos k) j).trans
    ((div_le_div_of_nonneg_right (by linarith : ‖b i‖ ≤ 1+‖b i‖)
      (sq_nonneg _)).trans_eq ?_)
  field_simp

public theorem Orbit.no_simple (h : Orbit c p q)
    (early : ∀ i, 0 < i → i < q → point c p i ≠ p) (ne : b 0 ≠ 0) :
    let Q := simple q (point c p) b
    ¬ ∀ x, Esc c x → Q x + Q (-x) = (2*x)^2 * Q (quad c x) := by
  intro Q inv
  let P (i : ℕ) (z : ℂ) :=
    b i * ∏ j ∈ (Finset.range q).erase i, (z-point c p j)
  let H (z : ℂ) := ∑ i ∈ Finset.range q, P i z
  have d : Differentiable ℂ H := by unfold H P; fun_prop
  have loc : H =ᶠ[𝓝 ((7/2:ℝ):ℂ)] (fun _ ↦ 0) := by
    have e : ‖((7/2:ℝ):ℂ)‖ = 7/2 := Complex.norm_of_nonneg (by norm_num)
    filter_upwards [continuous_norm.continuousAt.eventually
      (Ioo_mem_nhds (show 3 < ‖((7/2:ℝ):ℂ)‖ by rw [e]; norm_num)
        (show ‖((7/2:ℝ):ℂ)‖ < 4 by rw [e]; norm_num))] with z hz
    have he : H z = Q z * ∏ i ∈ Finset.range q, (z-point c p i) := by
      rw [show Q = simple q (point c p) b from rfl,simple,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have nz : z-point c p i ≠ 0 := sub_ne_zero.mpr fun a ↦ by
        have v := hz.1
        rw [a] at v
        linarith [h.norm i]
      unfold P
      rw [← Finset.mul_prod_erase _ (fun j ↦ (z-point c p j)) hi]
      field_simp
    rw [he,show Q z = 0 from h.annulus_zero (simple_controlled q _ b) inv hz.1 hz.2,zero_mul]
  have an : AnalyticOnNhd ℂ H univ := fun z _ ↦ d.analyticAt z
  have all := an.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ _) loc
  have m : H p = 0 := all (mem_univ p)
  have hi := Finset.mem_range.mpr h.pos
  have e (i : ℕ) (_ : i ∈ Finset.range q) (n : i ≠ 0) : P i p = 0 := by
    have t := Finset.mem_erase.mpr ⟨n.symm,hi⟩
    unfold P
    rw [Finset.prod_eq_zero t (by simp [point]),mul_zero]
  rw [show H p = P 0 p from Finset.sum_eq_single_of_mem 0 hi e] at m
  apply mul_ne_zero ne _ m
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr
    (early j (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)
      (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)).symm

end NeutralCycle

end
end MandelbrotArea.Periods
