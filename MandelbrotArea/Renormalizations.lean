module

public import MandelbrotArea.Satellite
public import MandelbrotArea.RealIntersections
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Renormalizations with at most one point in a central intersection

This condition works for both primitive and satellite restrictions.
No common charts, tower, nesting or combinatorics are imposed. At
unbounded such periods the critical orbit has no repetitions.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


/-- The central little filled Julia set meets each of its nontrivial
translates in at most one point. -/
public structure Level (c : ℂ) (q : ℕ) (U V : Set ℂ) : Prop where
  period : 1 < q
  restriction : QuadraticLike ((quad c)^[q]) U V
  critical : 0 ∈ filled ((quad c)^[q]) U
  thin : ∀ i : ℕ, 0 < i → i < q →
    (filled ((quad c)^[q]) U ∩ (quad c)^[i] '' filled ((quad c)^[q]) U).Subsingleton

@[expose] public def HasLevel (c : ℂ) (q : ℕ) := ∃ U V, Level c q U V

@[expose] public def UnboundedLevels (c : ℂ) := ∃ᶠ q : ℕ in atTop, HasLevel c q

variable {c : ℂ} {U V : Set ℂ} {q : ℕ}

public lemma Primitive.level (h : Primitive c q U V) : Level c q U V := by
  refine ⟨h.period,h.restriction,h.critical,fun i p l ↦ ?_⟩
  have e := (h.separate 0 i p l).inter_eq
  simp only [iterate_zero,image_id] at e
  rw [e]
  exact subsingleton_empty

public lemma DoubleSatellite.level (h : DoubleSatellite c q U V) : Level c (2*q) U V := by
  refine ⟨by have := h.pos; omega,h.restriction,h.critical,fun i p l ↦ ?_⟩
  obtain ⟨z,_,_,m⟩ := h.meet
  have e := m 0 i p l
  simp only [iterate_zero,image_id] at e
  rw [e]
  split
  · exact subsingleton_singleton
  · exact subsingleton_empty

public lemma PrimitiveInfinite.unbounded (h : PrimitiveInfinite c) : UnboundedLevels c := by
  obtain ⟨q,U,V,s,_,d,_⟩ := h
  exact frequently_atTop.mpr fun i ↦ by
    obtain ⟨j,l⟩ := (s.tendsto_atTop.eventually (eventually_ge_atTop i)).exists
    exact ⟨q j,l,U j,V j,(d j).level⟩

public lemma QuadraticLike.neg_source {x : ℂ} (h : QuadraticLike ((quad c)^[q]) U V)
    (p : 0 < q) (a : x ∈ U) : -x ∈ U := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨φ,ψ,d⟩ := h.charts
  obtain ⟨z,hz,rfl⟩ := d.source.bij.surjOn a
  have b := d.symmetry hz
  have s := d.source.bij.mapsTo (Charts.neg_mem hz)
  rw [quad,quad,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at b
  rcases b with e|e
  · have k := d.source.bij.injOn (Charts.neg_mem hz) hz e
    have l : z = 0 := neg_eq_self.mp k
    rw [l,d.center,neg_zero]
    exact h.critical_mem
  · rwa [e] at s

public lemma QuadraticLike.neg_filled {x : ℂ} (h : QuadraticLike ((quad c)^[q]) U V)
    (p : 0 < q) (a : x ∈ filled ((quad c)^[q]) U) : -x ∈ filled ((quad c)^[q]) U := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have y : (quad c)^[n+1] (-x) = (quad c)^[n+1] x := by
    rw [iterate_succ_apply,iterate_succ_apply,quad,neg_sq,quad]
  intro i
  cases i with
  | zero => exact h.neg_source (Nat.succ_pos _) (a 0)
  | succ i => rw [iterate_succ_apply,y]; exact a (i+1)

namespace Level

variable (h : Level c q U V)
include h

public lemma pos : 0 < q := zero_lt_one.trans h.period

public lemma connected : IsConnected (filled ((quad c)^[q]) U) :=
  h.restriction.connected (continuous_iff_continuousAt.mpr fun z ↦
    (iterate_entire c q z (mem_univ _)).continuousAt) (iterate_open _ _) h.critical

public lemma multiple (m : ℕ) : (quad c)^[m*q] 0 ∈ filled ((quad c)^[q]) U := by
  rw [mul_comm,iterate_mul]
  intro i
  rw [← iterate_add_apply]
  exact h.critical _

public lemma visit (m : ℕ) :
    (quad c)^[m] 0 ∈ (quad c)^[m%q] '' filled ((quad c)^[q]) U :=
  ⟨_,h.multiple (m/q),by rw [← iterate_add_apply,mul_comm (m/q),Nat.mod_add_div]⟩

omit h in
public lemma advance :
    MapsTo ((quad c)^[q]) (filled ((quad c)^[q]) U) (filled ((quad c)^[q]) U) :=
  fun _ hx j ↦ hx (j+1)

public lemma common {x : ℂ} {i : ℕ} (p : 0 < i) (l : i < q)
    (m : x ∈ filled ((quad c)^[q]) U) (s : x ∈ (quad c)^[i] '' filled ((quad c)^[q]) U) :
    (quad c)^[q] x = x := by
  refine h.thin i p l ⟨advance m,?_⟩ ⟨m,s⟩
  obtain ⟨z,hz,rfl⟩ := s
  exact ⟨_,advance hz,by rw [← iterate_add_apply,← iterate_add_apply,add_comm]⟩

end Level

namespace UnboundedLevels

variable (h : UnboundedLevels c)
include h

public lemma infinite : InfiniteReturns c := by
  apply frequently_atTop.mpr
  intro i
  obtain ⟨q,l,U,V,d⟩ := frequently_atTop.mp h (i+1)
  refine ⟨q-1,by omega,U,V,?_⟩
  rw [Nat.sub_add_cancel d.pos]
  exact ⟨d.restriction,d.critical⟩

public lemma no_repeat (n : ℕ) {i : ℕ} (p : 0 < i) :
    (quad c)^[i] ((quad c)^[n] 0) ≠ (quad c)^[n] 0 := by
  intro e
  obtain ⟨q,l,U,V,d⟩ := frequently_atTop.mp h (n+i+1)
  have a : (quad c)^[q] 0 ∈ filled ((quad c)^[q]) U := Level.advance d.critical
  have r : (quad c)^[i] ((quad c)^[q] 0) = (quad c)^[q] 0 := by
    rw [← Nat.sub_add_cancel (show n ≤ q by omega),iterate_add_apply,
      ← iterate_add_apply,add_comm i,iterate_add_apply,e]
  have k := d.common p (by omega) a ⟨_,a,r⟩
  have b := d.restriction.critical_fiber (x := (quad c)^[q] 0) (a 0) k
  rw [← Nat.sub_add_cancel d.pos,zero_start] at b
  exact h.infinite.no_center _ b

public lemma avoids (d : Level c q U V) {i : ℕ} (p : ¬ q ∣ i) :
    (quad c)^[i] 0 ∉ filled ((quad c)^[q]) U := by
  intro e
  have g : 0 < i % q := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero p)
  exact h.no_repeat i d.pos (d.common g (Nat.mod_lt _ d.pos) e (d.visit i))

end UnboundedLevels

end
end MandelbrotArea.Periods.Renorm
