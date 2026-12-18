module

public import MandelbrotArea.Taylor
public import Ray.Multibrot.RayEqn
public import Ray.Multibrot.Shell
import Mathlib.Tactic.Ring

/-!
Write Cⱼ(z) for Ray's `cascade 2 j z`. We have C₀(z) = z ψ(1/z) for the
exterior map ψ. The identity Cⱼ₊₁ = Cⱼ² + z^(2^(j+1)-1) C₀ gives a
triangular recurrence when solved *backwards* in j at each positive degree.
-/

open Finset Filter
open scoped Topology

namespace MandelbrotArea

@[expose] public def shift (j : ℕ) : ℕ := 2 ^ (j + 1) - 1

public lemma shift_pos (j : ℕ) : 0 < shift j := by
  have h := Nat.lt_two_pow_self (n := j + 1)
  unfold shift
  omega

@[expose] public noncomputable def a (j n : ℕ) : ℂ := coeff (cascade 2 j) n

private lemma analytic (j : ℕ) : AnalyticAt ℂ (cascade 2 j) 0 :=
  (cascade_analytic (by simp)).analyticAt

public lemma a_constant (j : ℕ) : a j 0 = 1 := by
  simp [a, coeff]

public lemma a_exterior (n : ℕ) : a 0 (n + 1) = bcoeff 2 n := by
  apply coeff_congr (g := pray 2)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz using cascade_zero hz

/-- The high levels have no positive-degree terms below degree 2^j. -/
public lemma a_vanish {j n : ℕ} (h : n + 1 < 2 ^ j) : a j (n + 1) = 0 := by
  have hz := coeff_vanish ((analytic j).fun_sub (analyticAt_const (v := (1 : ℂ))))
    (cascade_approx (d := 2) (n := j)) h
  unfold coeff at hz
  rw [iteratedDeriv_fun_sub (analytic j).contDiffAt contDiffAt_const,
    iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero n), sub_zero] at hz
  exact hz

private lemma square (j n : ℕ) :
    coeff (fun z ↦ cascade 2 j z * cascade 2 j z) (n + 1) =
      2 * a j (n + 1) + ∑ i ∈ range n, a j (i + 1) * a j (n - i) := by
  rw [coeff_mul (analytic j) (analytic j), sum_range_succ, sum_range_succ']
  simp only [← a.eq_def, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_self, a_constant, mul_one,
    one_mul]
  ring

/-- The two endpoint terms of the square contribute 2 aⱼ,ₙ₊₁. All other terms
on level j or 0 have strictly smaller degree. -/
public theorem a_recurrence (j n : ℕ) :
    a j (n + 1) = (a (j + 1) (n + 1) -
      (∑ i ∈ range n, a j (i + 1) * a j (n - i)) -
      (if shift j ≤ n + 1 then a 0 (n + 1 - shift j) else 0)) / 2 := by
  have eq : cascade 2 (j + 1) =ᶠ[𝓝 0] fun z ↦
      cascade 2 j z * cascade 2 j z + z ^ shift j * cascade 2 0 z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [cascade_succ hz, cascade_zero hz, pow_two, shift]
  have h := coeff_congr eq (n + 1)
  have hg : AnalyticAt ℂ (fun z ↦ z ^ shift j * cascade 2 0 z) 0 :=
    (analyticAt_id.fun_pow _).fun_mul (analytic 0)
  rw [coeff_add ((analytic j).fun_mul (analytic j)) hg, square, coeff_shift (analytic 0)] at h
  rw [show a (j + 1) (n + 1) = _ from h]
  unfold a
  ring

end MandelbrotArea
