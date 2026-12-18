module

public import MandelbrotArea.RescaledBlock
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Scale estimates for two independent perturbations

One term of the sum bounds the linear effects relative to the
current distance from zero. The last term also bounds the overall
zoom.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Run

variable {W : Window} {A : Run W} {i : ℕ}

namespace Admissible

variable (h : A.Admissible)
include h

public lemma budget (u : i ≤ A.m) : A.E i ≤ 1/10000000 :=
  (A.E_mono u).trans h.small

public lemma term (u : i < A.m) :
    A.D i^2 ≤ 1/10000000 * A.L (i+1) := by
  have t := h.budget u
  rw [E_next] at t
  exact (div_le_iff₀ (A.L_pos u)).mp (by linarith [A.E_nn i])

public lemma relative (u : i < A.m) :
    A.D i ≤ 3/10000000 * ‖W.Z A.s i‖ := by
  have v := h.term u
  rw [L_next] at v
  apply (mul_le_mul_iff_left₀ (A.D_pos u.le)).mp
  have t := mul_le_mul (A.factor_le u) (A.L_le_D i) (A.L_nn i)
    (by positivity : 0 ≤ 3*‖W.Z A.s i‖)
  linarith

public lemma tiny (u : i < A.m) : A.D i ≤ 1/1000000 := by
  linarith [h.relative u,A.bounded i u]

public lemma tau_tiny : ‖A.τ‖ ≤ 1/1000000 := (A.tau_le 0).trans (h.tiny A.pos)

public lemma enlarged {w : ℂ} (a : ‖w‖ ≤ 7) :
    ‖A.s + A.τ*w‖ ≤ 3 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  nlinarith [A.room,h.tau_tiny,A.tau_pos]

public lemma rho_tiny : ‖A.ρ‖ ≤ 1/100000 := by
  let i := A.m-1
  have v : i+1 = A.m := Nat.sub_add_cancel A.pos
  have u : i < A.m := v ▸ Nat.lt_succ_self _
  have l := A.L_next i
  have t : ‖W.factor A.s i‖ * A.L i ≤ 3*‖W.Z A.s i‖*A.D i :=
    mul_le_mul (A.factor_le u) (A.L_le_D i) (A.L_nn i) (by positivity)
  have b := mul_le_mul (A.bounded i u) (h.tiny u) (A.D_nn i) (by norm_num)
  rw [v,A.L_last] at l
  linarith

end Admissible

public lemma start_L (A : Run W) : ‖A.ρ‖^2 ≤ 2*A.L 0 := by
  change ‖A.ρ‖^2 ≤ 2*(‖A.ρ‖^2 * ‖W.alpha A.s 0‖)
  have t := (A.good.partial_bounds A.inside (by norm_num : ‖(0:ℂ)‖ ≤ 12)).2.1
  nlinarith [mul_le_mul_of_nonneg_left t (sq_nonneg ‖A.ρ‖)]

public lemma param_bound (A : Run W) {w : ℂ} (p : ‖w‖ ≤ 7) (i : ℕ) :
    ‖A.τ*w‖ ≤ 7*A.D i := by
  rw [norm_mul,mul_comm]
  exact mul_le_mul p (A.tau_le i) (norm_nonneg _) (by norm_num)

public lemma delta_bound (A : Run W) {w u : ℂ} (p : ‖w‖ ≤ 7) (q : ‖u‖ ≤ 16) (i : ℕ) :
    ‖W.U A.s i*(A.τ*w) + W.V A.s i*(A.ρ^2*u)‖ ≤ 16*A.D i := by
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_pow,D,L]
  linarith [mul_le_mul_of_nonneg_left p
      (show 0 ≤ ‖A.τ‖ * ‖W.U A.s i‖ by positivity),
    mul_le_mul_of_nonneg_left q (show 0 ≤ ‖A.ρ‖^2 * ‖W.V A.s i‖ by positivity),
    mul_nonneg A.tau_pos.le (norm_nonneg (W.U A.s i)),A.tau_pos]

end Run

end
end MandelbrotArea.Periods.Renorm
