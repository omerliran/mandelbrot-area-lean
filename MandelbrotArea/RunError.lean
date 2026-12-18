module

public import MandelbrotArea.RunScales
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
# Taylor error for a whole block

Subtract the joint linear response in parameter and squared input.
At every step only the new quadratic remainder is charged. All
previous remainders are transported by the actual dynamical derivative.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Run

variable {W : Window} (A : Run W) (w u : ℂ)

@[expose] public def diff (i : ℕ) :=
  W.spine (A.s + A.τ*w) (A.ρ^2*u) i - W.Z A.s i

@[expose] public def error (i : ℕ) :=
  A.diff w u i - (W.U A.s i*(A.τ*w) + W.V A.s i*(A.ρ^2*u))

public lemma identity (i : ℕ) :
    A.error w u (i+1) = W.factor A.s i * A.error w u i +
      (W.flat (A.s+A.τ*w) ((W.Z A.s i)^2 +
        (2*W.Z A.s i*A.diff w u i + A.diff w u i^2)) - W.flat A.s ((W.Z A.s i)^2) -
        (W.beta A.s ((W.Z A.s i)^2)*(A.τ*w) +
         W.alpha A.s ((W.Z A.s i)^2)*(2*W.Z A.s i*A.diff w u i + A.diff w u i^2))) +
      W.alpha A.s ((W.Z A.s i)^2) * A.diff w u i^2 := by
  have d : W.Z A.s i ^ 2 + (2*W.Z A.s i*A.diff w u i + A.diff w u i^2) =
      W.spine (A.s + A.τ*w) (A.ρ^2*u) i ^ 2 := by unfold diff; ring
  rw [error,error,d,diff,Window.spine_next,Window.F,Window.Z_sq,Window.U_next,Window.V_next]
  simp only [Window.factor,Window.Z,diff]
  ring

variable {A w u} {i : ℕ}

namespace Admissible

variable (h : A.Admissible) (p : ‖w‖ ≤ 7) (q : ‖u‖ ≤ 16)
include h p q

private lemma first :
    ‖A.error w u 0‖ ≤ 1000 * A.L 0 * A.E 0 := by
  have b : ‖A.τ*w‖+‖A.ρ^2*u‖ ≤ 39*A.D 0 := by
    have a := A.param_bound p 0
    have t : ‖A.ρ^2*u‖ ≤ 2*A.L 0 * 16 := by
      rw [norm_mul,norm_pow]
      exact mul_le_mul A.start_L q (norm_nonneg _) (mul_nonneg (by norm_num) (A.L_nn _))
    linarith [A.L_le_D 0]
  have t := h.tiny A.pos
  have e := A.good.taylor A.inside (by norm_num : ‖(0:ℂ)‖ ≤ 12)
    (show ‖A.τ*w‖+‖A.ρ^2*u‖ < 1 by linarith)
  rw [zero_add] at e
  rw [E_zero,mul_assoc,mul_div_cancel₀ _ (A.L_pos (Nat.zero_le _)).ne']
  exact e.trans (by linarith [pow_le_pow_left₀ (by positivity) b 2,sq_nonneg (A.D 0)])

private lemma change (v : i ≤ A.m)
    (e : ‖A.error w u i‖ ≤ 1000 * A.L i * A.E i) :
    ‖A.diff w u i‖ ≤ 17*A.D i := by
  unfold error at e
  have k := norm_sub_norm_le (A.diff w u i)
    (W.U A.s i*(A.τ*w) + W.V A.s i*(A.ρ^2*u))
  linarith [A.delta_bound p q i,mul_le_mul_of_nonneg_left (h.budget v) (A.L_nn i),A.L_le_D i,
    A.L_nn i]

omit q in
private lemma quadratic (v : i < A.m) (b : ‖A.diff w u i‖ ≤ 17*A.D i) :
    ‖A.error w u (i+1)‖ ≤ ‖W.factor A.s i‖ * ‖A.error w u i‖ + 1000*A.D i^2 := by
  have r : ‖A.diff w u i‖ ≤ 1/10 := by linarith [h.tiny v]
  have d : ‖A.τ*w‖ + ‖2*W.Z A.s i*A.diff w u i + A.diff w u i^2‖ ≤ 100*A.D i := by
    apply le_trans (add_le_add (A.param_bound p i) (norm_add_le _ _))
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,norm_pow]
    linarith [mul_le_mul_of_nonneg_right (A.bounded i v) (norm_nonneg (A.diff w u i)),
      mul_le_mul_of_nonneg_left r (norm_nonneg (A.diff w u i)),A.D_nn i]
  have y := A.good.taylor A.inside (A.square v) (d.trans_lt (by linarith [h.tiny v]))
  rw [identity]
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_mul,norm_mul,norm_pow]
  have a := (A.good.partial_bounds A.inside (A.square v)).2.2
  linarith [mul_le_mul a (pow_le_pow_left₀ (norm_nonneg _) b 2) (sq_nonneg _) (by norm_num),
    pow_le_pow_left₀ (by positivity) d 2,sq_nonneg (A.D i)]

public theorem taylor (v : i ≤ A.m) : ‖A.error w u i‖ ≤ 1000*A.L i*A.E i := by
  induction i with
  | zero => exact h.first p q
  | succ i ih =>
    have u := ih (Nat.le_of_succ_le v)
    apply (h.quadratic p v (h.change p q (Nat.le_of_succ_le v) u)).trans
    rw [E_next,mul_add,mul_assoc 1000 (A.L (i+1)) (_ / _),mul_div_cancel₀ _ (A.L_pos v).ne',
      L_next]
    linarith [mul_le_mul_of_nonneg_left u (norm_nonneg (W.factor A.s i))]

public theorem displaced (v : i ≤ A.m) : ‖A.diff w u i‖ ≤ 17*A.D i :=
  h.change p q v (h.taylor p q v)

end Admissible

end Run

end
end MandelbrotArea.Periods.Renorm
