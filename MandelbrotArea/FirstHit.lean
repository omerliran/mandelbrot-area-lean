module

public import MandelbrotArea.CriticalRecords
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
# Moving right to the first center of bounded period

We use the least parameter to the right where one of the indicated
iterates vanishes. No root isolation or selection of a real component
with the desired itinerary is assumed.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

public structure Hit (a : ℝ) (i : ℕ) : Prop where
  pos : 0 < i
  vanishes : Q a i = 0
  first : ∀ j, 0 < j → j < i → Q a j ≠ 0

public structure Leg (c a : ℝ) (q : ℕ) : Prop where
  lt : c < a
  free : ∀ t ∈ Ico c a, ∀ i, 0 < i → i ≤ q → Q t i ≠ 0

variable {a c : ℝ} {q i j : ℕ}

public lemma StrictRecord.first (r : StrictRecord c q) :
    ∃ a i, Leg c a q ∧ i ≤ q ∧ Hit a i := by
  classical
  let S := ⋃ i ∈ Icc 1 q, {t : ℝ | Q t i = 0}
  have b : IsClosed S :=
    (finite_Icc _ _).isClosed_biUnion (fun i _ ↦ isClosed_eq (continuous_Q i) continuous_const)
  have z : (0:ℝ) ∈ Icc c 0 ∩ S :=
    ⟨⟨r.negative.le,le_rfl⟩,mem_iUnion₂.mpr ⟨1,⟨le_rfl,r.pos⟩,by simp [Q,quad]⟩⟩
  obtain ⟨a,ha,m⟩ := (isCompact_Icc.inter_right b).exists_isMinOn ⟨0,z⟩ continuousOn_id
  have e : ∃ i, 0 < i ∧ i ≤ q ∧ Q a i = 0 := by
    obtain ⟨i,h,k⟩ := mem_iUnion₂.mp ha.2
    exact ⟨i,h.1,h.2,k⟩
  let i := Nat.find e
  obtain ⟨p,u,y⟩ : 0 < i ∧ i ≤ q ∧ Q a i = 0 := Nat.find_spec e
  have l : c < a := lt_of_le_of_ne ha.1.1 (by
    rintro rfl
    exact r.nonzero p u y)
  refine ⟨a,i,⟨l,fun t ht j v w d ↦ ?_⟩,u,⟨p,y,fun j v w d ↦ ?_⟩⟩
  · have t0 : t ∈ Icc c 0 ∩ S :=
      ⟨⟨ht.1,ht.2.le.trans ha.1.2⟩,mem_iUnion₂.mpr ⟨j,⟨v,w⟩,d⟩⟩
    exact ht.2.not_ge (m t0)
  · exact Nat.find_min e w ⟨v,w.le.trans u,d⟩

namespace Hit
variable (h : Hit a i)
include h

public lemma complex : critical (i-1) (a:ℂ) = 0 ∧ ∀ k < i-1, critical k (a:ℂ) ≠ 0 := by
  constructor
  · rw [crit_Q,Nat.sub_add_cancel h.pos,h.vanishes,Complex.ofReal_zero]
  · intro k l
    rw [crit_Q,Complex.ofReal_ne_zero]
    exact h.first (k+1) (Nat.succ_pos _) (by omega)

public lemma positive : 0 < u a i*d a i := by
  have b := Transverse.center_positive h.complex.1 h.complex.2
  rwa [Nat.sub_add_cancel h.pos] at b

public lemma repeated (p : 0 < j) : Q a (j+i) = Q a j ∧ u a (j+i) = u a j := by
  induction j,p using Nat.le_induction with
  | base =>
    rw [show 1+i=i+1 by omega,Q_next,u_next,h.vanishes]
    simp [Q,u_next,quad]
  | succ j _ ih =>
    rw [Nat.succ_add,Q_next,Q_next,u_next,u_next,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

end Hit

end RealBounds

end
end MandelbrotArea.Periods.Renorm
