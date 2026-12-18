module

public import MandelbrotArea.FlatTaylor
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
# Local data at an arbitrary complex parameter

The two scale factors are computed from partial derivatives at a
single point of a good window. The finite sum allows different
amounts of expansion at different steps.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Window

variable (W : Window) (s : ℂ)

@[expose] public def Z (i : ℕ) := W.spine s 0 i

public lemma Z_sq (i : ℕ) : W.Z s (i+1) = W.flat s (W.Z s i ^ 2) := by
  rw [Z,Z,spine_next,F]

public lemma final_mark (m : ℕ) :
    mark (W.param s) (W.q*(m+1)) 1 = W.V s m * W.Z s m := by
  rw [mark,mul_one,V_original]
  have e := W.orbit_blocks s 0 (m+1)
  rw [mul_zero] at e
  rw [e,← spine_sq,zero_pow (by decide : 2 ≠ 0),Z]
  ring

end Window

/-- Local coordinates for an (m+1)-fold return to the window. -/
public structure Run (W : Window) where
  s : ℂ
  m : ℕ
  pos : 0 < m
  good : W.Good
  inside : ‖s‖ ≤ 3
  bounded : ∀ i < m, ‖W.Z s i‖ ≤ 13/5
  last : ‖W.V s m * W.Z s m‖ ≤ 5/2
  active : ∀ i ≤ m, W.V s i ≠ 0
  moves : W.U s m ≠ 0

/-- Generic finite sum, including the initial Taylor error. -/
@[expose] public def load (l d : ℕ → ℝ) (n : ℕ) : ℝ :=
  d 0 ^ 2 / l 0 + ∑ i ∈ Finset.range n, d i ^ 2 / l (i+1)

namespace Run

variable {W : Window} (A : Run W)

@[expose] public def ρ := (W.V A.s A.m)⁻¹
@[expose] public def τ := A.ρ / W.U A.s A.m
@[expose] public def L (i : ℕ) := ‖A.ρ‖^2 * ‖W.V A.s i‖
@[expose] public def D (i : ℕ) := A.L i + ‖A.τ‖ * ‖W.U A.s i‖ + ‖A.τ‖
@[expose] public def E (i : ℕ) := load A.L A.D i

/-- Control of the accumulated error and separation of the earlier
critical images from the return disk. -/
public structure Admissible : Prop where
  small : A.E A.m ≤ 1/10000000
  away : ∀ i < A.m, 10*‖A.ρ‖ ≤ ‖W.Z A.s i‖

public lemma rho_ne : A.ρ ≠ 0 := inv_ne_zero (A.active _ le_rfl)
public lemma tau_ne : A.τ ≠ 0 := div_ne_zero A.rho_ne A.moves
public lemma rho_pos : 0 < ‖A.ρ‖ := norm_pos_iff.mpr A.rho_ne
public lemma tau_pos : 0 < ‖A.τ‖ := norm_pos_iff.mpr A.tau_ne

public lemma L_pos {i} (h : i ≤ A.m) : 0 < A.L i :=
  mul_pos (sq_pos_of_pos A.rho_pos) (norm_pos_iff.mpr (A.active i h))

public lemma L_nn (i) : 0 ≤ A.L i := by unfold L; positivity

public lemma L_le_D (i) : A.L i ≤ A.D i := by
  unfold D
  linarith [mul_nonneg A.tau_pos.le (norm_nonneg (W.U A.s i)),A.tau_pos]

public lemma D_pos {i} (h : i ≤ A.m) : 0 < A.D i := (A.L_pos h).trans_le (A.L_le_D _)

public lemma D_nn (i) : 0 ≤ A.D i := (A.L_nn i).trans (A.L_le_D _)

public lemma tau_le (i) : ‖A.τ‖ ≤ A.D i := by
  unfold D
  exact le_add_of_nonneg_left (add_nonneg (A.L_nn _) (by positivity))

public lemma L_next (i) : A.L (i+1) = ‖W.factor A.s i‖ * A.L i := by
  rw [L,L,Window.V_next,norm_mul]
  ring

public lemma L_last : A.L A.m = ‖A.ρ‖ := by
  have := norm_pos_iff.mpr (A.active _ le_rfl)
  rw [L,ρ,norm_inv]
  field_simp

public lemma E_zero : A.E 0 = A.D 0^2 / A.L 0 := by simp [E,load]

public lemma E_next (i) : A.E (i+1) = A.E i + A.D i^2 / A.L (i+1) := by
  rw [E,E,load,load,Finset.sum_range_succ,add_assoc]

public lemma E_mono : Monotone A.E := by
  apply monotone_nat_of_le_succ
  intro i
  rw [E_next]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (A.L_nn _))

public lemma E_nn (i) : 0 ≤ A.E i :=
  (show 0 ≤ A.E 0 by rw [E_zero]; exact div_nonneg (sq_nonneg _) (A.L_nn _)).trans
    (A.E_mono (Nat.zero_le i))

public lemma room : ‖A.s‖ ≤ 27/10 := by
  have e := A.good.approx A.s 0 (A.inside.trans (by norm_num)) (by norm_num)
  have b := A.bounded 0 A.pos
  change ‖W.flat A.s 0‖ ≤ _ at b
  rw [Window.err,add_zero,norm_sub_rev] at e
  linarith [norm_sub_norm_le A.s (W.flat A.s 0)]

public lemma square {i} (h : i < A.m) : ‖W.Z A.s i ^ 2‖ ≤ 12 := by
  rw [norm_pow]
  nlinarith [A.bounded i h,norm_nonneg (W.Z A.s i)]

public lemma factor_le {i} (h : i < A.m) :
    ‖W.factor A.s i‖ ≤ 3 * ‖W.Z A.s i‖ := by
  rw [Window.factor,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  change ‖W.alpha A.s (W.Z A.s i ^ 2)‖ * (2*‖W.Z A.s i‖) ≤ _
  nlinarith [(A.good.partial_bounds A.inside (A.square h)).2.2,norm_nonneg (W.Z A.s i)]

end Run

end
end MandelbrotArea.Periods.Renorm
