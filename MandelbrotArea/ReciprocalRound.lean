module

public import MandelbrotArea.ReciprocalCenter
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
# Improved moment bounds for a round terminal disk
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

public lemma Sheet.affine (s : Sheet g) (h : ∀ z ∈ disk, g z = b + d*z) :
    first g = 0 ∧ second g = 0 := by
  have k := h 0 Charts.center_mem
  rw [mul_zero,add_zero] at k
  have a : g =ᶠ[𝓝 0] fun z ↦ b + d*z := mem_of_superset (ball_mem_nhds _ one_pos) h
  have v : deriv g 0 = d := by
    rw [a.deriv_eq]
    simp
  have e : ratio g =ᶠ[𝓝 0] fun _ ↦ 1 := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z p
    by_cases y : z = 0
    · exact y.symm ▸ s.one
    have j := s.difference p
    rw [h _ p,k,add_sub_cancel_left,v,mul_comm z d] at j
    apply mul_right_cancel₀ (mul_ne_zero (v ▸ s.regular : d ≠ 0) y)
    rw [one_mul]
    exact j
  simp [first,second,e.deriv_eq,e.deriv.deriv_eq,deriv_const']

public theorem round_chart (h : Isolated a n R) :
    ∃ f, Chain a n f ∧ ‖deriv f 0‖ = R / ‖dyn a n‖ ∧
      first (chart a f n) = 0 ∧ second (chart a f n) = 0 := by
  obtain ⟨f,t⟩ := h.pull (Nat.zero_le n)
  have j : ∀ z ∈ disk, chart a f n z = critical n a + (R:ℂ)*z := by
    intro z p
    simpa only [Nat.sub_zero,chart,comp_apply] using t.1.solves _ p
  have l : Chain a n f := by
    refine ⟨⟨t.1.ana,t.1.inj⟩,t.2,?_⟩
    intro x k y u e
    change chart a f n x = chart a f n y at e
    rw [j _ k,j _ u] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.pos.ne') (add_left_cancel e)
  have e := t.origin h.nonzero (Nat.zero_le _)
  rw [orbitRadius,show dyn a 0 = 1 from rfl,norm_one,mul_one] at e
  exact ⟨f,l,e,(l.sheet le_rfl).affine j⟩

public theorem round_tail (h : Isolated a n R) (q : i ≤ n) :
    ‖moment a 1 i - moment a 1 n‖ * R ≤ 2*‖dyn a n‖ ∧
    ‖moment a 2 i - moment a 2 n‖ * R^2 ≤ ‖dyn a n‖^2 := by
  obtain ⟨f,l,e,b,v⟩ := round_chart h
  have p := norm_pos_iff.mpr h.nonzero
  have x := (l.sheet q).norm_first
  have y := (l.sheet q).norm_second
  rw [← sub_zero (first (chart a f i)),← b,(l.record q).1,(l.record le_rfl).1,
    sub_sub_sub_cancel_left,← sub_mul,norm_mul,norm_sub_rev,e,← mul_div_assoc,
    div_le_iff₀ p] at x
  rw [← sub_zero (second (chart a f i)),← v,(l.record q).2,(l.record le_rfl).2,
    add_sub_add_left_eq_sub,← sub_mul,norm_mul,norm_pow,e,div_pow,← mul_div_assoc,
    div_le_iff₀ (sq_pos_of_pos p),one_mul] at y
  exact ⟨x,y⟩

public theorem round_moments (h : Isolated a n R) :
    ‖moment a 1 n‖ * R ≤ 2*‖dyn a n‖ ∧ ‖moment a 2 n‖ * R^2 ≤ ‖dyn a n‖^2 := by
  simpa only [show ∀ m, moment a m 0 = 0 by simp [moment],zero_sub,norm_neg]
    using round_tail h (Nat.zero_le n)

public lemma real_moment (t : ℝ) (n : ℕ) :
    ‖moment t 2 n‖ = ∑ i ∈ Finset.range n, ‖coeff t i‖^2 := by
  have h (i : ℕ) : coeff t i^2 = (↑(‖coeff t i‖^2):ℂ) := by
    unfold coeff
    rw [← RealBounds.coe_dyn,RealBounds.crit_Q]
    generalize (dyn (t:ℂ) i).re = w
    generalize RealBounds.Q t (i+1) = v
    rw [show (w:ℂ)/(2*v) = (↑(w/(2*v)):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow]
  unfold moment
  simp_rw [h]
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
