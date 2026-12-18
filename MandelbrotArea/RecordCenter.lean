module

public import MandelbrotArea.LegSigns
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
# A canonical center at every oriented record

The first parameter to the right having a critical zero of period at most
the given record period must have that exact period. In particular the
centers chosen for successive real renormalizations are strictly ordered.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c a b : ℝ} {q i j : ℕ}

namespace StrictRecord
variable (r : StrictRecord c q)
include r

public lemma exact_period (l : Leg c a q) (k : Hit a i) (h : i ≤ q) : i = q := by
  by_contra! t
  have p : 0 < q-i := by omega
  let j := q-i
  have s : 0 < j := p
  have e : j+i=q := Nat.sub_add_cancel h
  have u := l.orientation k h
  have d0 : d c (1+i) < 0 := by
    rw [add_comm 1,d_next _ k.pos]
    linarith
  have w (z : ℕ) (m : 0 < z) (v : z < j) : 0 < Q c (z+i)*Q c z :=
    l.matching k m (by omega)
  have d1 := compare_d s w d0.ne
  rw [e] at d1
  have d2 : d c q*d c j < 0 := by
    rw [mul_right_comm] at d1
    exact neg_of_mul_pos_left d1 d0.le
  have s1 := compare_shift s (r.nonzero k.pos h) w
  rw [e] at s1
  have v := r.earlier _ s (by have := k.pos; omega)
  have t1 : (Q c q-Q c j)*Q c j < 0 := by
    nlinarith [sq_lt_sq.mpr v,sq_nonneg (Q c q-Q c j)]
  have m := l.matching k s e.le
  rw [e] at m
  have d3 := pos_negative (pos_swap s1) t1
  rw [mul_comm] at d3
  have d4 := pos_negative m d3
  have b0 := mul_pos_of_neg_of_neg r.orientation d4
  rw [show Q c q*d c q*(Q c q*d c j)=(Q c q)^2*(d c q*d c j) by ring] at b0
  exact b0.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) d2.le)

public theorem center : ∃ a, Leg c a q ∧ Hit a q := by
  obtain ⟨a,i,l,h,k⟩ := r.first
  rw [r.exact_period l k h] at k
  exact ⟨a,l,k⟩

public def root : ℝ := Classical.choose r.center

public lemma leg : Leg c r.root q := (Classical.choose_spec r.center).1
public lemma hit : Hit r.root q := (Classical.choose_spec r.center).2

public lemma nearest (p : c ≤ a) (v : 0 < i) (b : i ≤ q) (e : Q a i = 0) :
    r.root ≤ a := by
  by_contra! t
  exact r.leg.free _ ⟨p,t⟩ i v b e

public lemma closer (s : StrictRecord c j) (h : q < j) : s.root < r.root := by
  have l := s.nearest r.leg.lt.le r.pos h.le r.hit.vanishes
  apply lt_of_le_of_ne l
  intro e
  apply s.hit.first q r.pos h
  rw [e,r.hit.vanishes]

public theorem same (p : 0 < i) (l : i < q) : 0 < Q c i*Q r.root i := by
  have v : Q r.root i ≠ 0 := r.hit.first _ p l
  have t : 0 < Q r.root i*Q r.root i := mul_self_pos.mpr v
  have k : ∀ᶠ y in 𝓝[<] r.root, 0 < Q y i*Q r.root i :=
    ((continuous_Q i).mul continuous_const).continuousWithinAt |>.eventually (lt_mem_nhds t)
  obtain ⟨y,b,a⟩ := (k.and (eventually_mem_set.mpr (Ico_mem_nhdsLT r.leg.lt))).exists
  exact pos_trans (r.leg.sign p l.le a) b

end StrictRecord

public theorem Row.real_center (r : Row c q) :
    ∃ a : ℝ, c < a ∧ Hit a q ∧
      (∀ i, 0 < i → i < q → 0 < Q c i*Q a i) ∧
      ∀ t ∈ Ico c a, ∀ i, 0 < i → i ≤ q → Q t i ≠ 0 :=
  ⟨r.record.root,r.record.leg.lt,r.record.hit,fun _ ↦ r.record.same,r.record.leg.free⟩

end RealBounds

end
end MandelbrotArea.Periods.Renorm
