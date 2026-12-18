module

public import MandelbrotArea.KneadingRim
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite sign cylinders are trapped in return windows

The signs up to q plus the next period already suffice. At a tie
between the first two return distances the q-step orbit becomes
constant after its second term. A later sign change precludes this
throughout the entire interval of parameters.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

public lemma same_tail (p : 0 < q) (e : |Q z (q+q)| = |Q z q|) (m : ℕ) :
    Q z (q*(m+2)) = Q z (q+q) := by
  have j : Q z (q+(q+q)) = Q z (q+q) := by
    have t : Q z ((q+q)+1) = Q z (q+1) := by
      rw [Q_next,Q_next,← sq_abs (Q z (q+q)),e,sq_abs]
    have d (i : ℕ) : Q z (i+((q+q)+1)) = Q z (i+(q+1)) := by
      induction i with
      | zero => simpa using t
      | succ i ih => rw [Nat.succ_add,Nat.succ_add,Q_next,Q_next,ih]
    simpa only [show q-1+(q+q+1)=q+(q+q) by omega,
      show q-1+(q+1)=q+q by omega] using d (q-1)
  induction m with
  | zero => rw [Nat.zero_add,mul_two]
  | succ m ih =>
    apply Eq.trans _ j
    rw [show m+1+2=m+2+1 by omega,Nat.mul_succ,add_comm]
    exact Complex.ofReal_injective (by rw [coe_Q,coe_Q,iterate_add_apply,iterate_add_apply,
      ← coe_Q z (q*(m+2)),ih,coe_Q])

public lemma keeps_sign (a : Agree x y n) (p : 0 < i) (l : i ≤ n) (e : 0 < j) (k : j ≤ n)
    (h : Q x i * Q x j < 0) : Q y i * Q y j < 0 := by
  have t := mul_pos (a _ p l) (a _ e k)
  rw [show Q x i * Q y i * (Q x j * Q y j) = Q x i * Q x j * (Q y i * Q y j)
    by ring] at t
  exact neg_of_mul_pos_right t h.le

public lemma later_sign (t : Row x (q*(m+2))) (p : 0 < q) :
    0 < Q x (q*(m+3)) * Q x q := by
  have a := row_shift t p (lt_mul_of_one_lt_right p (show 1 < m+2 by omega)) 1
  rw [mul_one,add_comm,← Nat.mul_succ] at a
  exact a

public lemma no_tie (r : Row x q) (t : Row x (q*(m+2))) (h : Agree x z (q*(m+3))) :
    |Q z (q+q)| ≠ |Q z q| := by
  intro e
  have p := r.pos
  have k : q+q ≤ q*(m+3) := by rw [Nat.mul_add]; omega
  have a := keeps_sign h (by omega : 0 < q+q) k p (by omega) r.flips
  have b := pos_trans (pos_swap (h _ (by positivity) le_rfl))
    (pos_trans (later_sign t p) (h q p (by omega)))
  rw [same_tail p e (m+1)] at b
  exact a.not_ge b.le

public lemma less_twice (r : Row x q) (t : Row x (q*(m+2))) (h : Agree x y (q*(m+3))) :
    |Q y (q+q)| < |Q y q| := by
  by_contra! e
  let f (z : ℝ) := |Q z (q+q)| - |Q z q|
  have u : Continuous f := (continuous_Q _).abs.sub (continuous_Q _).abs
  obtain ⟨z,hz,v⟩ := intermediate_value_uIcc u.continuousOn
    (show (0:ℝ) ∈ uIcc (f x) (f y) from mem_uIcc.mpr
      (Or.inl ⟨sub_nonpos.mpr r.track.closer.le,sub_nonneg.mpr e⟩))
  exact no_tie r t (h.through hz) (sub_eq_zero.mp v)

public theorem force {W : Window} (g : W.Good) (b : (x:ℂ) ∈ W.box)
    (r : Row x W.q) (t : Row x (W.q*(m+2))) (h : Agree x y (W.q*(m+3))) :
    (y:ℂ) ∈ W.box :=
  interval g b fun _ p ↦ less_twice r t (h.through p)

variable {b : ℕ → ℕ}

public lemma row (s : Pattern b (x:ℂ)) (i : ℕ) : Row x (periods b i) := by
  refine ⟨s.coverage.2.1.unbounded,?_⟩
  obtain ⟨T,a,k,t⟩ := s.realizes
  rw [← Nest.periods_eq a k]
  by_cases e : (T.W i).q = 1
  · exact Or.inl e
  obtain ⟨V,p,_⟩ := Nest.restriction t i (by have := (T.W i).qp; omega)
  exact Or.inr ⟨_,V,p.level⟩

public theorem unique (s : Pattern b (x:ℂ)) (h : Same x y) : x=y := by
  obtain ⟨T,a,k,t⟩ := s.realizes
  apply Complex.ofReal_injective
  apply Nest.unique t
  refine mem_iInter.mpr fun i ↦ ?_
  apply force (T.good i) (Nest.box_mem t i) (m:=b i)
  · rw [Nest.periods_eq a k]; exact row s i
  · rw [Nest.periods_eq a k]; exact row s (i+1)
  exact fun j l _ ↦ h j l

end
end MandelbrotArea.Periods.Renorm.Kneading
