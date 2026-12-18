module

public import MandelbrotArea.EndpointRatio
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
# A two-sided universal scale bound at every real level

No a priori size hypotheses enter this result. We also give a variable
factor estimate when an even larger normalized interval can be used.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c k : ℝ} {q : ℕ}

namespace Track
variable (r : Track c q)
include r

public lemma symmetric (a : 1 < k) (h : ∀ i, 0 < i → i < q → k*|Q c q| ≤ far c q i) :
    Collar c q q (-(k*|Q c q|)) (k*|Q c q|) := by
  have t : |Q c q| < k*|Q c q| :=
    lt_mul_of_one_lt_left (abs_pos.mpr r.nonzero) a
  have u (x : ℝ) (p : x ∈ tile c q q) : |x| < k*|Q c q| :=
    (inside_far p).trans_lt (r.close.trans_lt t)
  refine ⟨(abs_lt.mp (u _ ⟨le_rfl,ordered _ _ _⟩)).1,
    (abs_lt.mp (u _ ⟨ordered _ _ _,le_rfl⟩)).2,fun i p l e _ b ↦ ?_⟩
  exact (h i p (lt_of_le_of_ne l e)).not_gt
    (max_lt (abs_lt.mpr (b (in_first _ _ _))) (abs_lt.mpr (b (in_last _ _ _))))

public lemma compare (a : 1 < k) (b : Collar c q q (-(k*|Q c q|)) (k*|Q c q|)) :
    (k-1)*|Q c q-Q c (q+q)| ≤ (k+1)*weight c q q ∧
    (k-1)*weight c q q ≤ (k+1)*|Q c q-Q c (q+q)| := by
  let x := Q c q
  let y := Q c (q+q)
  let d := weight c q q
  have v : 0 < |x| := abs_pos.mpr r.nonzero
  have h : |y| ≤ |x| := r.closer.le
  have t : y^2 ≤ x^2 := sq_le_sq.mpr h
  have e : 0 ≤ x*(x-y) := by nlinarith [sq_nonneg (x-y)]
  have s : 0 ≤ (k-1)*(x*(x-y)) := mul_nonneg (by linarith) e
  have w : 0 ≤ d := by unfold d weight; positivity
  have m : Controls d x y (k*x) := by
    apply r.control r.pos le_rfl b
    rcases le_total 0 x with p|p
    · exact Or.inr (by change k*x=k*|x|; rw [abs_of_nonneg p])
    · exact Or.inl (by change k*x= -(k*|x|); rw [abs_of_nonpos p]; ring)
  have n : Controls d x y (-(k*x)) := by
    apply r.control r.pos le_rfl b
    rcases le_total 0 x with p|p
    · exact Or.inl (by change -(k*x)= -(k*|x|); rw [abs_of_nonneg p])
    · exact Or.inr (by change -(k*x)=k*|x|; rw [abs_of_nonpos p]; ring)
  have g := m.2 (by linarith : 0 ≤ (y-x)*(x-k*x))
  have f := n.1 (by linarith : 0 ≤ (x-y)*(y- -(k*x)))
  rw [show x-k*x= -((k-1)*x) by ring,abs_neg,abs_mul,abs_of_pos (sub_pos.mpr a)] at g
  rw [show x- -(k*x)=(k+1)*x by ring,abs_mul,abs_of_pos (by linarith : 0 < k+1)] at f
  have l : |y-k*x| ≤ (k+1)*|x| := by
    have o := abs_sub y (k*x)
    rw [abs_mul,abs_of_pos (by linarith : 0 < k)] at o
    linarith
  have u : (k-1)*|x| ≤ |y- -(k*x)| := by
    have o := abs_sub (y- -(k*x)) y
    rw [show y- -(k*x)-y=k*x by ring,abs_mul,abs_of_pos (by linarith : 0 < k)] at o
    linarith
  change (k-1)*|x-y| ≤ (k+1)*d ∧ (k-1)*d ≤ (k+1)*|x-y|
  constructor <;> apply (mul_le_mul_iff_left₀ v).mp
  · linarith [mul_le_mul_of_nonneg_left l w]
  · linarith [mul_le_mul_of_nonneg_left u w]

variable (flip : Q c (q+q)*Q c q < 0)
include flip

public lemma turn :
    |Q c q| < |Q c (q+q) - Q c q| ∧ |Q c (q+q) - Q c q| < 2*|Q c q| := by
  constructor
  · exact sq_lt_sq.mp (by nlinarith [sq_nonneg (Q c (q+q))])
  · linarith [abs_sub (Q c (q+q)) (Q c q),r.closer]

public theorem scale (a : 1 < k)
    (h : ∀ i, 0 < i → i < q → k*|Q c q| ≤ far c q i) :
    k-1 < (k+1)*|Q c q| * ‖dyn (c:ℂ) (q-1)‖ ∧
    (k-1)*|Q c q| * ‖dyn (c:ℂ) (q-1)‖ < 2*(k+1) := by
  obtain ⟨l,u⟩ := r.compare a (r.symmetric a h)
  obtain ⟨v,w⟩ := r.turn flip
  rw [abs_sub_comm] at v w
  rw [weight] at l u
  have p := abs_pos.mpr r.nonzero
  constructor <;> apply (mul_lt_mul_iff_left₀ p).mp
  · linarith [mul_lt_mul_of_pos_left v (show 0 < k-1 by linarith)]
  · linarith [mul_lt_mul_of_pos_left w (show 0 < k+1 by linarith)]

public theorem derivative :
    3/43 < |Q c q| * ‖dyn (c:ℂ) (q-1)‖ ∧ |Q c q| * ‖dyn (c:ℂ) (q-1)‖ < 86/3 := by
  obtain ⟨l,u⟩ := r.scale flip (by norm_num : (1:ℝ) < 23/20) (fun _ ↦ r.padded (crosses flip))
  constructor <;> linarith

end Track

namespace Row
variable (r : Row c q)
include r

public theorem scale (a : 1 < k)
    (h : ∀ i, 0 < i → i < q → k*|Q c q| ≤ far c q i) :
    k-1 < (k+1)*|Q c q| * ‖dyn (c:ℂ) (q-1)‖ ∧
    (k-1)*|Q c q| * ‖dyn (c:ℂ) (q-1)‖ < 2*(k+1) := by
  exact r.track.scale r.flips a h

public theorem derivative :
    3/43 < |Q c q| * ‖dyn (c:ℂ) (q-1)‖ ∧ |Q c q| * ‖dyn (c:ℂ) (q-1)‖ < 86/3 := by
  exact r.track.derivative r.flips

public theorem multiplier : 6/43 < ‖dyn (c:ℂ) q‖ ∧ ‖dyn (c:ℂ) q‖ < 172/3 := by
  have t : critical (q-1) (c:ℂ) = Q c q := by rw [← zero_start,Nat.sub_add_cancel r.pos,coe_Q]
  have e := dyn_succ (c:ℂ) (q-1)
  rw [Nat.sub_add_cancel r.pos,t] at e
  rw [e,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,Complex.norm_real,Real.norm_eq_abs]
  constructor <;> linarith [r.derivative.1,r.derivative.2]

end Row

end RealBounds

end
end MandelbrotArea.Periods.Renorm
