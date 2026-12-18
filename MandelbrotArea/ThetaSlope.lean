module

public import MandelbrotArea.ThetaRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# No finite left derivative at the positive endpoint

Normalize the radius to one. Monotonicity allows finite sets of
coefficients to witness arbitrarily large difference quotients.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm

@[expose] public def profile (x : ℝ) := (theta P ((x:ℂ)/4)).re

@[expose] public def coeff (n : ℕ) := jump (multiplex grids) n
@[expose] public def slopeTerm (x : ℝ) (n : ℕ) :=
  coeff n * ∑ i ∈ Finset.range (n+1), x^i

public theorem profile_series {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) :
    HasSum (fun n ↦ coeff n * x^(n+1)) (profile x) := by
  have u : ‖(x:ℂ)/4‖ ≤ 1/4 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right b (by norm_num)
  have m := (mass_series _).mp (inside u).hasSum
  have g : HasSum (fun n ↦ ((coeff n * x^(n+1):ℝ):ℂ)) (theta P ((x:ℂ)/4)) := by
    refine m.congr_fun ?_
    intro n
    unfold coeff jump
    push_cast
    rw [div_pow]
    ring
  simpa only [Complex.ofReal_re,profile] using Complex.hasSum_re g

public lemma slope_sum {x : ℝ} (a : 0 ≤ x) (b : x < 1) :
    HasSum (slopeTerm x) ((profile 1 - profile x)/(1-x)) := by
  refine (((profile_series zero_le_one le_rfl).sub (profile_series a b.le)).div_const _).congr_fun ?_
  intro n
  rw [one_pow,mul_one,slopeTerm,← mul_one_sub,← geom_sum_mul_neg]
  have h := sub_pos.mpr b
  field_simp

public theorem infinite_slope :
    Tendsto (fun x : ℝ ↦ (profile 1 - profile x)/(1-x)) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun C ↦ ?_
  have k : ∃ s : Finset ℕ, C < ∑ n ∈ s, coeff n * (n+1) := by
    by_contra! h
    apply slow
    apply summable_of_sum_le (c:=C) (fun n ↦ by unfold momentCost jump; positivity)
    intro l
    apply le_trans _ (h l)
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [momentCost,pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold jump; positivity)
  obtain ⟨s,v⟩ := k
  have w (n : ℕ) : Tendsto (fun x ↦ slopeTerm x n) (𝓝[<] 1) (𝓝 (coeff n*(n+1))) := by
    have u : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [slopeTerm] using
      (tendsto_finsetSum (Finset.range (n+1)) (fun i _ ↦ u.pow i)).const_mul (coeff n)
  have z := tendsto_finsetSum s (fun n _ ↦ w n)
  filter_upwards [z.eventually_const_lt v, Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)]
    with x l hx
  exact l.le.trans (((slope_sum hx.1.le hx.2).summable.sum_le_tsum _ (fun n _ ↦ by
    unfold slopeTerm coeff jump
    have := hx.1
    positivity)).trans_eq (slope_sum hx.1.le hx.2).tsum_eq)

end
end MandelbrotArea.LatticeTheta
