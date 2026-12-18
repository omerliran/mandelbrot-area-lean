module

public import MandelbrotArea.RescalePowerDepth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Derivative and image bounds for repeated full return blocks
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Powers
variable {C U₀ : ℝ}

/-- A single block with a starting offset measured in units of
the squared critical value. -/
public theorem one (o : critical n c ≠ 0) (p : 1 ≤ A) (v : 1 ≤ T)
    (h : Contacts.Deep c n (1000*(A*T))) (u : ‖dyn c (n+1)‖ ≤ A)
    (l : dist x c ≤ T*‖critical n c‖^2) :
    (∀ i < n, (quad c)^[i] x ≠ 0) ∧
      dist ((quad c)^[n+1] x) c ≤ 9*(A*T)^2*‖critical n c‖^2 ∧
      ‖mulAt c x (n+1)‖ ≤ 6*A^2*T := by
  obtain ⟨r,F⟩ := chart o (one_le_mul_of_one_le_of_one_le p v) h
  have g := norm_pos_iff.mpr o
  have w : 0 < ‖dyn c n‖ :=
    pos_of_mul_pos_right (F.width.trans_eq F.size.symm) F.radius.le
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at u
  have a := one_pos.trans_le p
  have b := one_pos.trans_le v
  have X : x ∈ closedBall c r := by
    apply mem_closedBall.mpr
    apply l.trans
    apply le_of_mul_le_mul_right _ w
    rw [F.size]
    linarith only [F.width,mul_le_mul_of_nonneg_right u
      (show 0 ≤ T*‖critical n c‖ by positivity)]
  refine ⟨fun i d e ↦ ?_,?_,?_⟩
  · have q := F.prior d X
    rw [e,norm_zero] at q
    linarith only [q,F.width]
  · rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (F.nearby X) 2]
  linarith only [F.weight X,mul_le_mul_of_nonneg_right u
    (show 0 ≤ A*T by positivity)]

/-- The constants can depend on the number of blocks, but not on
the period, the parameter or the absolute scale. -/
public theorem blocks (k : ℕ) (p : 1 ≤ A) :
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧ ∀ {c : ℂ} {n j : ℕ}, critical n c ≠ 0 →
      Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A → j ≤ k →
      dist (critical (j*(n+1)) c) c ≤ T*‖critical n c‖^2 ∧
      ‖dyn c (j*(n+1))‖ ≤ T := by
  induction k with
  | zero =>
    refine ⟨1,1,le_rfl,le_rfl,?_⟩
    intro c n j _ _ _ e
    rw [Nat.eq_zero_of_le_zero e,zero_mul]
    simp [critical,dyn,orbit]
  | succ k ih =>
    obtain ⟨B,T,b,t,V⟩ := ih
    let D := 9*(A*T)^2
    have a := one_pos.trans_le p
    have u := one_pos.trans_le t
    have L : T ≤ D := by
      have m := le_mul_of_one_le_left u.le p
      unfold D
      linarith only [m,one_le_mul_of_one_le_of_one_le p t,sq_nonneg (A*T-1)]
    refine ⟨max B (1000*(A*T)),D,b.trans (le_max_left _ _),t.trans L,?_⟩
    intro c n j o h g v
    have r {i : ℕ} (e : i ≤ k) := V o (weaker h (le_max_left _ _)) g e
    cases j with
    | zero =>
      obtain ⟨G,E⟩ := r (Nat.zero_le k)
      exact ⟨G.trans (mul_le_mul_of_nonneg_right L (sq_nonneg _)),E.trans L⟩
    | succ j =>
      obtain ⟨G,E⟩ := r (Nat.le_of_succ_le_succ v)
      obtain ⟨_,y,z⟩ := one o p t (weaker h (le_max_right _ _)) g G
      rw [Nat.succ_mul,dyn_tail,← critical_split,norm_mul]
      refine ⟨y,(mul_le_mul z E (norm_nonneg _) (by positivity)).trans ?_⟩
      unfold D
      linarith only [sq_nonneg (A*T)]

public theorem fixed_multiples (k : ℕ) (p : 1 ≤ A) :
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧ ∀ {c : ℂ} {n : ℕ}, critical n c ≠ 0 →
      Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
      (∀ j ≤ k, ‖dyn c (j*(n+1))‖ ≤ T) ∧
      ∀ i < k*(n+1), critical i c = 0 → ∃ j ≤ k, i+1 = j*(n+1) := by
  obtain ⟨B,T,b,t,V⟩ := blocks k p
  refine ⟨max B (1000*(A*T)),T,b.trans (le_max_left _ _),t,?_⟩
  intro c n o h g
  have v (j) (l : j ≤ k) := V o (weaker h (le_max_left _ _)) g l
  refine ⟨fun _ l ↦ (v _ l).2,?_⟩
  intro i l e
  let j := i/(n+1)
  let m := i%(n+1)
  have y : j < k := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr l
  have u : m < n+1 := Nat.mod_lt _ (Nat.succ_pos n)
  have w : i = j*(n+1)+m := by
    unfold j m
    rw [Nat.mul_comm,Nat.div_add_mod]
  by_cases d : m < n
  · have G := (one o p t (weaker h (le_max_right _ _)) g (v j y.le).1).1 _ d
    rw [w,← critical_split] at e
    exact False.elim (G e)
  have r : m = n := by omega
  refine ⟨j+1,y,?_⟩
  rw [w,r,Nat.succ_mul,Nat.add_assoc]

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
