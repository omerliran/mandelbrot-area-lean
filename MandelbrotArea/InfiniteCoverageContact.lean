module

public import MandelbrotArea.ContactPaths
public import MandelbrotArea.HighPeriods
public import MandelbrotArea.AutomaticLevels
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic

/-!
# The unique contact and the period of the connected groups
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

variable {c x y z a : ℂ} {D k R r : ℝ} {U : ↑components}

open Envelope Julia

variable {S T X Y : Set ℂ} {q i j d n m : ℕ}

/-- All noncentral translates that touch the central filled set touch
at the same point. This includes crossed renormalizations. -/
public theorem same_contact (s : Level c q S T)
    (a : 0 < i) (b : i < q) (u : 0 < j) (v : j < q)
    (h : x ∈ filled ((quad c)^[q]) S) (l : x ∈ tile c q S i)
    (g : y ∈ filled ((quad c)^[q]) S) (k : y ∈ tile c q S j) : x = y := by
  let n := (i+j)%q
  have m : n < q := Nat.mod_lt _ s.pos
  have t : (quad c)^[i] y ∈ tile c q S n := pushed k i
  have w : (quad c)^[j] x ∈ tile c q S n := by
    simpa [n,add_comm j i] using pushed l j
  have h₁ : (quad c)^[i] y ∈ tile c q S i := ⟨y,g,rfl⟩
  have h₂ : (quad c)^[j] x ∈ tile c q S j := ⟨x,h,rfl⟩
  rcases Nat.eq_zero_or_pos n with p|p
  · rw [p,tile_zero] at t
    have e : (quad c)^[i] x = (quad c)^[i] y :=
      (contact_period s a b h l).trans (s.thin i a b ⟨h,l⟩ ⟨t,h₁⟩)
    have d := congrArg ((quad c)^[q-i]) e
    rwa [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel b.le,
      s.common a b h l,s.common u v g k] at d
  -- The other three translates form a connected path outside index zero.
  let A := tile c q S i ∪ tile c q S n ∪ tile c q S j
  have f : Family (body c) A :=
    ((tile_family s b.le).union (tile_family s m.le)).union (tile_family s v.le)
  have co : IsPreconnected A :=
    ((tile_conn s i).2.union _ h₁ t (tile_conn s n).2).union _ (.inr w) h₂ (tile_conn s j).2
  have fin : (filled ((quad c)^[q]) S ∩ A).Finite := by
    unfold A
    rw [inter_union_distrib_left,inter_union_distrib_left]
    exact ((s.thin i a b).finite.union (s.thin n p m).finite).union (s.thin j u v).finite
  exact connected_finite ((Envelope.central s).inter s.connected.2 f co) fin
    ⟨h,.inl (.inl l)⟩ ⟨g,.inr k⟩

/-- In the disjoint case the grouping period equals the return period.
Otherwise the period is the least period of the unique contact.
The extra point is only used to prove connectedness within each residue. -/
public structure Grouping (c : ℂ) (q : ℕ) (S : Set ℂ) (d : ℕ) (x : ℂ) : Prop where
  pos : 0 < d
  divides : d ∣ q
  inside : x ∈ filled ((quad c)^[q]) S
  marked : d = q ∨ IsPeriodicPt (quad c) d x
  labels : ∀ i, 0 < i → i < q → ∀ y ∈ filled ((quad c)^[q]) S,
    y ∈ tile c q S i → d ∣ i

public theorem grouping (s : Level c q S T) : ∃ d x, Grouping c q S d x := by
  by_cases h : ∃ i, 0 < i ∧ i < q ∧
      ∃ x ∈ filled ((quad c)^[q]) S, x ∈ tile c q S i
  · obtain ⟨i,a,b,x,g,l⟩ := h
    have w : IsPeriodicPt (quad c) q x := s.common a b g l
    refine ⟨minimalPeriod (quad c) x,x,w.minimalPeriod_pos s.pos,w.minimalPeriod_dvd,
      g,.inr (isPeriodicPt_minimalPeriod _ _),?_⟩
    intro j u v y r k
    obtain rfl := same_contact s a b u v g l r k
    exact (show IsPeriodicPt (quad c) j x from contact_period s u v g k).minimalPeriod_dvd
  exact ⟨q,0,s.pos,dvd_refl _,s.critical,.inl rfl,
    fun i a b y r k ↦ (h ⟨i,a,b,y,r,k⟩).elim⟩

public lemma Grouping.residue (g : Grouping c q S d x) (u : i < q) (_v : j < q)
    (a : y ∈ tile c q S i) (b : y ∈ tile c q S j) : i%d = j%d := by
  have l := pushed b (q-i)
  have h : (q-i+j)%q%d = 0 := by
    rcases Nat.eq_zero_or_pos ((q-i+j)%q) with h|h
    · rw [h,Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd (g.labels _ h (Nat.mod_lt _ (by omega)) _
      (wrap a u.le) l)
  rw [Nat.mod_mod_of_dvd _ g.divides] at h
  have e : q-i+i ≡ q-i+j [MOD d] := by
    rw [Nat.ModEq,Nat.sub_add_cancel u.le,Nat.mod_eq_zero_of_dvd g.divides,h]
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) e

public lemma Grouping.common (g : Grouping c q S d x) (u : i < q) :
    (quad c)^[i%d] x ∈ tile c q S i := by
  refine ⟨x,g.inside,?_⟩
  rcases g.marked with h|h
  · rw [h,Nat.mod_eq_of_lt u]
  exact (h.iterate_mod_apply _).symm

end
end MandelbrotArea.Periods.Renorm.Coverage
