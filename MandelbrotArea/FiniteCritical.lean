module

public import MandelbrotArea.NoLanding
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Which finite critical orbits belong to the exceptional set?

Every bounded eventually periodic critical orbit is attracting only
when zero itself is periodic. In particular a nonzero antipodal
pair on a critical orbit gives a point of the exceptional set.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {i j : ℕ}

@[expose] public def finiteCritical (c : ℂ) := (Set.range (point c 0)).Finite

public theorem finite_of_repeat (e : IsPeriodicPt (quad c) j (point c 0 i)) (p : 0 < j) :
    finiteCritical c := by
  apply ((finite_Iio (j+i)).image (point c 0)).subset
  rintro _ ⟨k,rfl⟩
  by_cases l : k < i
  · exact ⟨k,show k < j+i by omega,rfl⟩
  refine ⟨(k-i)%j+i,show (k-i)%j+i < j+i from Nat.add_lt_add_right (Nat.mod_lt _ p) _,?_⟩
  unfold point at e ⊢
  rw [iterate_add_apply,e.iterate_mod_apply,← iterate_add_apply,Nat.sub_add_cancel (not_lt.mp l)]

namespace finiteCritical
variable (h : finiteCritical c)
include h

public lemma mem : c ∈ M := by
  obtain ⟨b,r⟩ := (Set.Finite.image (fun z : ℂ ↦ ‖z‖) h).bddAbove
  exact ⟨b,fun k ↦ r ⟨_,⟨k,rfl⟩,rfl⟩⟩

public theorem center (m : c ∈ ⋃ q, test q) : c ∈ centers := by
  rw [← union_layer] at m
  obtain ⟨q,hq⟩ := mem_iUnion.mp m
  obtain ⟨z,u⟩ := mem_test.mp (mem_layer.mp hq).1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.pos.ne'
  obtain ⟨p,v,d,_⟩ := critical_phase u
  have l : Phase c p n := ⟨hq,v,d⟩
  have b : p = 0 := by
    by_contra e
    have closed : IsClosed (Set.range (point c 0) \ {p}) := (Set.Finite.sdiff h).isClosed
    have y := closed.mem_of_tendsto d (Eventually.of_forall fun i ↦
      ⟨⟨(n+1)*i,by rw [point,iterate_mul]⟩,l.no_hit e i⟩)
    exact y.2 rfl
  subst p
  exact ⟨n,(zero_start _ _).symm.trans v.fix⟩

public lemma exceptional_of_not_center (p : c ∉ centers) : c ∈ exceptional :=
  ⟨h.mem,fun m ↦ p (h.center m)⟩

end finiteCritical

public theorem opposite (e : point c 0 (j+i) = -point c 0 i) (l : 0 < j)
    (v : point c 0 i ≠ 0) : finiteCritical c ∧ c ∈ exceptional := by
  have y : IsPeriodicPt (quad c) j (point c 0 (i+1)) := by
    change (quad c)^[j] ((quad c)^[i+1] 0) = (quad c)^[i+1] 0
    unfold point at e
    rw [← iterate_add_apply,← Nat.add_assoc,iterate_succ_apply',e,iterate_succ_apply' _ i,
      quad,quad,neg_sq]
  have m := finite_of_repeat y l
  refine ⟨m,m.exceptional_of_not_center ?_⟩
  rintro ⟨n,r⟩
  have h : IsPeriodicPt (quad c) (n+1) 0 := (zero_start _ _).trans r
  have d := (h.apply_iterate (j+i)).eq
  unfold point at e
  rw [e,iterate_succ_apply,quad,neg_sq,← quad,← iterate_succ_apply,(h.apply_iterate i).eq] at d
  exact v (neg_eq_self.mp d.symm)

end
end MandelbrotArea.Periods.ReturnJet
