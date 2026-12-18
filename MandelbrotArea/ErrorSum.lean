module

public import MandelbrotArea.ReturnCertificate
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A single sum for distortion along a critical return

With Aᵢ = t |Dᵢ| and Lᵢ = r |Pᵢ'|, use the dimensionless sum
of (Aᵢ+Lᵢ)²/Aᵢ₊₁. The running sum controls both the error in the
linear approximation and exclusion of shorter periods.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Return
noncomputable section

@[expose] public def scale (a : ℂ) (t : ℝ) (i : ℕ) := t*‖dyn a i‖

@[expose] public def linear (a : ℂ) (r : ℝ) (i : ℕ) := ‖deriv (critical i) a‖*r

@[expose] public def increment (a : ℂ) (r t : ℝ) (i : ℕ) : ℝ :=
  (scale a t i + linear a r i)^2 / scale a t (i+1)

@[expose] public def errorSum (a : ℂ) (r t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, increment a r t i

public structure Small (a : ℂ) (r t : ℝ) (n : ℕ) : Prop where
  rp : 0 < r
  tp : 0 < t
  nz : dyn a n ≠ 0
  bound : errorSum a r t n < 1

public lemma scale_succ (a : ℂ) (t : ℝ) (i : ℕ) :
    scale a t (i+1) = 2*‖critical i a‖*scale a t i := by
  rw [scale,scale,dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  ring

public lemma sum_succ (a : ℂ) (r t : ℝ) (i : ℕ) :
    errorSum a r t (i+1) = errorSum a r t i + increment a r t i :=
  Finset.sum_range_succ _ _

public lemma sum_mono (a : ℂ) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    Monotone (errorSum a r t) := by
  intro i j l
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    fun _ _ _ ↦ by unfold increment scale; positivity

public lemma dyn_before {a : ℂ} {i n : ℕ} (hn : dyn a n ≠ 0) (l : i ≤ n) : dyn a i ≠ 0 := by
  induction n,l using Nat.le_induction with
  | base => exact hn
  | succ n l ih =>
    rw [dyn_succ] at hn
    exact ih (right_ne_zero_of_mul hn)

/-- The preceding partial sum u can be charged only once. Even if the
whole remaining fraction 1-u is spent at the next step, the critical
orbit cannot pass through zero at this step. -/
private lemma separation {x y u v z : ℝ} (p : 0 < x) (q : 0 ≤ y)
    (a : 0 ≤ u) (b : 0 ≤ v) (l : u+v < 1) (e : (x+y)^2=2*z*x*v) :
    y + u*x < z := by
  by_contra! w
  have w1 := mul_le_mul_of_nonneg_right w (mul_nonneg p.le b)
  have w2 := mul_le_mul_of_nonneg_left (show v ≤ 1-u by linarith)
    (mul_nonneg (add_nonneg q (mul_nonneg a p.le)) p.le)
  have h : 0 < x-u*x := sub_pos.mpr (by nlinarith)
  linarith [sq_pos_of_pos h,sq_nonneg (u*x),sq_nonneg y,mul_nonneg (mul_nonneg q a) p.le]

namespace Small
variable {a : ℂ} {r t : ℝ} {i n : ℕ} (s : Small a r t n)
include s

public lemma previous (l : i ≤ n) : Small a r t i :=
  ⟨s.rp,s.tp,dyn_before s.nz l,lt_of_le_of_lt (sum_mono a r s.tp l) s.bound⟩

public lemma pos (l : i ≤ n) : 0 < scale a t i :=
  mul_pos s.tp (norm_pos_iff.mpr (dyn_before s.nz l))

public lemma linear_nn (i : ℕ) : 0 ≤ linear a r i := mul_nonneg (norm_nonneg _) s.rp.le

public lemma inc_nn (i : ℕ) : 0 ≤ increment a r t i :=
  div_nonneg (sq_nonneg _) (mul_nonneg s.tp.le (norm_nonneg _))

public lemma sum_nn (i : ℕ) : 0 ≤ errorSum a r t i :=
  Finset.sum_nonneg fun j _ ↦ s.inc_nn j

public lemma inc_eq (l : i < n) :
    (scale a t i + linear a r i)^2 = scale a t (i+1) * increment a r t i := by
  rw [increment,mul_div_cancel₀ _ (s.pos l).ne']

public lemma error : err a r n ≤ scale a t n * errorSum a r t n := by
  induction n with
  | zero => simp [err,errorSum]
  | succ i ih =>
    have u := s.previous (Nat.le_succ i)
    have p := s.pos (Nat.le_succ i)
    have d := ih u
    have k : change a r i ≤ scale a t i + linear a r i := by
      change linear a r i + err a r i ≤ _
      nlinarith [u.bound]
    have q : 0 ≤ change a r i := (norm_nonneg _).trans (movement
      (show dist a a ≤ r by simpa using s.rp.le) i)
    have m := pow_le_pow_left₀ q k 2
    rw [s.inc_eq (i := i) (Nat.lt_succ_self _)] at m
    rw [sum_succ,mul_add]
    refine add_le_add ?_ m
    rw [scale_succ,mul_assoc (2*‖critical i a‖) (scale a t i)]
    exact mul_le_mul_of_nonneg_left d (by positivity)

public lemma movement_le : change a r n ≤ scale a t n + linear a r n := by
  change linear a r n + err a r n ≤ _
  nlinarith [s.error,s.bound,s.pos le_rfl]

public theorem exclude (l : i < n) : change a r i < ‖critical i a‖ := by
  have u := s.previous l
  have k := u.bound
  rw [sum_succ] at k
  have e := s.inc_eq l
  rw [scale_succ] at e
  have bound := separation (s.pos (le_of_lt l)) (s.linear_nn _) (s.sum_nn _) (s.inc_nn _) k e
  change linear a r i + err a r i < _
  linarith [(s.previous l.le).error]

public theorem test (l : ‖critical n a‖ + scale a t n ≤ linear a r n) : Test a r n := by
  refine ⟨s.rp,?_,fun i hi _ ↦ s.exclude hi⟩
  change _ < linear a r n
  nlinarith [s.error,s.pos le_rfl,s.bound]

end Small

end
end MandelbrotArea.Periods.Return
