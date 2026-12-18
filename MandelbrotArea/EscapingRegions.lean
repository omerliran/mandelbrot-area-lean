module

public import MandelbrotArea.SeparateArms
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Every complementary region meets the escaping set

For a finite union of tested pieces, a complementary region in a disk
cannot lie inside the bounded-orbit set. A boundary patch inside the
disk would contradict the maximum principle with a nearby pole.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


open Envelope

public lemma frontier_piece (o : IsOpen D) :
    Disjoint (frontier (connectedComponentIn D x)) D := by
  apply disjoint_left.mpr
  rintro z ⟨s,t⟩ m
  obtain ⟨y,q,j⟩ := mem_closure_iff_nhds.mp s _
    (o.connectedComponentIn.mem_nhds (mem_connectedComponentIn m))
  have u := (connectedComponentIn_eq j).trans (connectedComponentIn_eq q).symm
  apply t
  rw [u,o.connectedComponentIn.interior_eq]
  exact mem_connectedComponentIn m

public lemma meets (o : IsOpen D) (l : D ⊆ ball p R)
    (u : x ∈ D) (d : p ∉ D) (a : 0 < R) : (frontier D ∩ ball p R).Nonempty := by
  by_contra e
  have b (y) (m : y ∈ ball p R) (j : y ∈ closure D) : y ∈ D :=
    interior_subset (by_contra fun v ↦ e ⟨y,⟨j,v⟩,m⟩)
  obtain ⟨z,_,q,t⟩ := isPreconnected_ball D (closure D)ᶜ o isClosed_closure.isOpen_compl
    (fun y m ↦ or_iff_not_imp_left.mpr fun i j ↦ i (b _ m j))
    ⟨_,l u,u⟩ ⟨_,mem_ball_self a,fun h ↦ d (b _ (mem_ball_self a) h)⟩
  exact t (subset_closure q)

public theorem escapes (k : c ∈ M) (s : Family (Julia.body c) S) (a : 0 < R) (b : p ∈ S)
    (m : x ∈ ball p R \ S) : ∃ y ∈ connectedComponentIn (ball p R \ S) x, y ∉ Julia.body c := by
  let O := ball p R \ S
  let D := connectedComponentIn O x
  have w : IsOpen O := isOpen_ball.sdiff s.finite.isClosed
  have o : IsOpen D := w.connectedComponentIn
  have l : D ⊆ O := connectedComponentIn_subset _ _
  have y : D ⊆ ball p R := l.trans sdiff_subset
  have t : IsCompact (closure D) :=
    (isCompact_closedBall p R).of_isClosed_subset isClosed_closure
      (closure_minimal (y.trans ball_subset_closedBall) isClosed_closedBall)
  have e := meets o y (mem_connectedComponentIn m) (fun z ↦ (l z).2 b) a
  have j : frontier D ∩ ball p R ⊆ S := fun _ v ↦ by_contra
    fun q ↦ disjoint_left.mp (frontier_piece w) v.1 ⟨v.2,q⟩
  by_contra! h
  have q : closure D ⊆ Julia.body c := closure_minimal h (Julia.body_compact k).isClosed
  obtain ⟨A,r,v,z,i,g⟩ := s.piece e j
  have G : ∀ᶠ y in 𝓝 z, y ∈ frontier D → y ∈ A := by
    filter_upwards [g,isOpen_ball.mem_nhds i.2] with y g t j using g ⟨j,t⟩
  have B : z ∈ closure (closure D)ᶜ := by
    rw [closure_compl]
    intro f
    obtain ⟨u,k,t⟩ := mem_closure_iff_nhds.mp i.1.1 _
      (mem_interior_iff_mem_nhds.mp (s.thick (j i) (interior_mono q f)))
    exact (l t).2 k
  obtain ⟨_,u,f⟩ := patch r t q i.1 B G
  exact (l u).2 (v f)

end
end MandelbrotArea.Periods.Renorm.Separation
