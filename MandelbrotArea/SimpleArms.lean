module

public import MandelbrotArea.SimpleGrouped
public import MandelbrotArea.Nesting
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Disjointness of every original group from the other realized tiles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c p x z : ℂ} {φ ψ g : ℂ → ℂ} {d N n i j : ℕ}
  {U W V Z T K : Set ℂ} {D E : ℕ → Set ℂ}

/-- After removing any subset of points on the other translates, each
tile is still connected and nonempty. In particular this applies to
one contact and to the set of all contacts at once. -/
@[expose] public def Uncut (c : ℂ) (d : ℕ) (U : Set ℂ) : Prop :=
  ∀ i < d, ∀ X : Set ℂ, (∀ z ∈ X, ∃ j < d, i ≠ j ∧ z ∈ tile c d U j) →
    IsConnected (tile c d U i \ X)

public lemma primitive_of_grouping (s : Level c d U V) (g : Grouping c d U d x) :
    Primitive c d U V := by
  refine ⟨s.period,s.restriction,s.critical,s.restriction.compact,s.connected,?_⟩
  intro i j l t
  refine disjoint_left.mpr fun _ a b ↦ l.ne ?_
  have r := g.residue (l.trans t) t a b
  rwa [Nat.mod_eq_of_lt (l.trans t),Nat.mod_eq_of_lt t] at r

public lemma uncut_primitive (s : Primitive c d U V) : Uncut c d U := by
  intro i h X t
  have b : Disjoint (tile c d U i) X := by
    refine disjoint_left.mpr fun y u v ↦ ?_
    obtain ⟨j,l,p,q⟩ := t _ v
    rcases lt_or_gt_of_ne p with r|r
    · exact disjoint_left.mp (s.separate i j r l) u q
    exact disjoint_left.mp (s.separate j i r h) q u
  rw [sdiff_eq_self_iff_disjoint.mpr b.symm]
  exact tile_conn s.level _

private lemma other_group (e : Cycle c d E) (s : Saturated c d E K)
    (a : K = filled ((quad c)^[d]) U) (l : i < d) (t : j < d) (n : i ≠ j) :
    Disjoint (E i) (tile c d U j) := by
  refine disjoint_left.mpr ?_
  intro y yi yj
  have hit := e.move l yi (d-j)
  have m : (i+(d-j))%d ≠ 0 := by
    intro k
    have v : i+(d-j) ≡ j+(d-j) [MOD d] := by
      rw [Nat.ModEq,k,Nat.add_sub_of_le t.le,Nat.mod_self]
    have w := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) v
    rw [Nat.ModEq,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt t] at w
    exact n w
  have wk := wrap yj t.le
  rw [← a] at wk
  exact disjoint_left.mp (s.disjoint _ (Nat.pos_of_ne_zero m) (Nat.mod_lt _ e.pos)) wk hit

/-- The image of the union of the central inverse components is dense
in each tile. Its points eventually enter one original group, so none
can lie in another tile. -/
public theorem uncut_saturation (e : Cycle c d E)
    (s : Saturated c d E (saturation c d (E 0)))
    (a : filled ((quad c)^[d]) U = saturation c d (E 0)) : Uncut c d U := by
  let g := (quad c)^[d]
  let D := fun n : ℕ ↦ connectedComponentIn (g^[n] ⁻¹' E 0) 0
  let A := ⋃ n, D n
  have z (n : ℕ) : (0:ℂ) ∈ D n :=
    mem_connectedComponentIn ((e.return_piece e.pos).iterate n e.critical)
  have conn : IsConnected A :=
    ⟨⟨0,mem_iUnion.mpr ⟨0,z _⟩⟩,isPreconnected_iUnion
      ⟨0,mem_iInter.mpr z⟩ (fun _ ↦ isPreconnected_connectedComponentIn)⟩
  have eq : filled g U = closure A := a
  intro i l X t
  apply (conn.image ((quad c)^[i]) (cont_point c i).continuousOn).subset_closure
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨x,eq.symm ▸ subset_closure hx,rfl⟩,?_⟩
    intro y
    obtain ⟨j,u,b,v⟩ := t _ y
    obtain ⟨n,m⟩ := mem_iUnion.mp hx
    have hit : g^[n] x ∈ E 0 := connectedComponentIn_subset (g^[n] ⁻¹' E 0) 0 m
    have first := e.move e.pos hit i
    rw [zero_add,Nat.mod_eq_of_lt l] at first
    have second := (tile_next j).iterate n v
    unfold g at first
    rw [← iterate_mul,← iterate_add_apply,add_comm,iterate_add_apply] at first
    rw [← iterate_mul] at second
    exact disjoint_left.mp (other_group e s a.symm l u b) first second
  · apply sdiff_subset.trans
    rw [tile,a]
    exact image_closure_subset_closure_image (cont_point c i)

/-- The conclusion holds for every choice of restriction at a grouped
period, by uniqueness of the central filled set. -/
public theorem Grouped.uncut (b : Grouped c d) (h : InfiniteReturns c)
    (t : Level c d U V) : Uncut c d U := by
  obtain ⟨q,S,T,x,s,g⟩ := b
  by_cases ne : d = q
  · subst q
    have f := uncut_primitive (primitive_of_grouping s g)
    have u := Envelope.unique t.pos t.restriction t.critical s.restriction s.critical
    unfold Uncut tile at f ⊢
    rwa [u]
  obtain ⟨Y,Z,y,_,a⟩ := g.realize s h t.period
  have u := Envelope.unique t.pos t.restriction t.critical y.restriction y.critical
  exact uncut_saturation (g.cycle s) (g.saturate s h ne) (u.trans (a ne))

end
end MandelbrotArea.Periods.Renorm.Coverage
