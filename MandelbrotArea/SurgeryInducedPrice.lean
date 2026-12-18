module

public import MandelbrotArea.SurgeryInducedEarlier
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Actual charts at earlier centers from induced return counts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

open Visits
variable {q N : ℕ} {K T W D : Set ℂ} {η : ℝ}

/-- A disk of parameter control and a disk of phase control need not
have the same radius. Their roles in the estimate are different. -/
public theorem price (d : Level (central V).val q S W)
    (p : 0 < r) (a : ball 0 r ⊆ S)
    (h : q ∣ n%period V) (e : ‖point (central V).val 0 n‖ ≤ r/4)
    (u : 0 < R) (v : ∀ z ∈ sphere (central V).val R, ‖dyn z n‖ ≤ B) :
    (R * jac V)^(n/period V) ≤
      8*((((n%period V)/q:ℕ):ℝ)+1)^Optimal.exponent * B := by
  have f := Nat.div_mul_cancel h
  have y := Nat.mod_lt n (period_pos V)
  have s := (before V (Dirichlet.center_in V)).weaken
    (show ((n%period V)/q)*q ≤ period V - 1 by omega)
  have t := Induced.returns d s p a (by rw [f,at_remainder];exact e)
  rw [f] at t
  have b := mul_le_mul_of_nonneg_left t
    (pow_nonneg (mul_nonneg u.le (jac_pos V).le) (n/period V))
  have k := mul_le_mul_of_nonneg_left (remainder_bound u v)
    (show 0 ≤ 8*((((n%period V)/q:ℕ):ℝ)+1)^Optimal.exponent by positivity)
  linarith only [b,k]

public theorem earlier_chart (d : Level (central V).val q S W)
    (p : 0 < r) (a : ball 0 r ⊆ S)
    (h : q ∣ n%period V) (e : ‖point (central V).val 0 n‖ ≤ r/4)
    (u : c ∉ attracting) (l : period V ≤ n) (k : 0 < L) (b : 0 < C)
    (v : ∀ z ∈ ball (central V).val (dist c (central V).val/L), ‖dyn z n‖ ≤ B)
    (s : 8*((((n%period V)/q:ℕ):ℝ)+1)^Optimal.exponent * B ≤ C^(n/period V)) :
    dist c (central V).val * jac V ≤ 2*L*C ∧
      Distortion.Chart c V (1/(4*(2*L*C))) (16*π) := by
  have y := center_dist_pos u V
  have j : dist c (central V).val/(2*L) < dist c (central V).val/L :=
    div_lt_div_of_pos_left y k (by linarith)
  have t := (price d p a h e (div_pos y (by positivity : 0 < 2*L))
    (fun z m ↦ v z (closedBall_subset_ball j (sphere_subset_closedBall m)))).trans s
  have z : dist c (central V).val * jac V ≤ 2*L*C := by
    have f := le_of_pow_le_pow_left₀ (Nat.div_pos l (period_pos V)).ne' b.le t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm C] at f
    exact f
  exact ⟨z,chart_at_center u (by positivity) z⟩
end Terminal

end
end MandelbrotArea.Periods.Surgery
