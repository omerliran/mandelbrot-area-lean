module

public import MandelbrotArea.InfiniteCoverageContact
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic

/-!
# Disjoint cycles of compact connected sets from arbitrary returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

variable {c x y z a : ℂ} {D k R r : ℝ} {U : ↑components}

open Envelope Julia

variable {S T X Y : Set ℂ} {q i j d n m : ℕ}

/-- Finite disjoint closed connected pieces as in the hypotheses of
McMullen, Complex dynamics and renormalization, Theorem 8.5.
The indexing starts with the critical piece. -/
public structure Cycle (c : ℂ) (d : ℕ) (E : ℕ → Set ℂ) : Prop where
  pos : 0 < d
  critical : 0 ∈ E 0
  compact : ∀ i < d, IsCompact (E i)
  connected : ∀ i < d, IsConnected (E i)
  subset : ∀ i < d, E i ⊆ body c
  disjoint : ∀ i < d, ∀ j < d, i ≠ j → Disjoint (E i) (E j)
  next : ∀ i < d, MapsTo (quad c) (E i) (E ((i+1)%d))

/-- Group the filled translates by the residue of their orbit label. -/
@[expose] public def piece (c : ℂ) (q : ℕ) (S : Set ℂ) (d i : ℕ) :=
  ⋃ j : {j : Fin q // j.val % d = i}, tile c q S j.val.val

public lemma mem_piece : y ∈ piece c q S d i ↔ ∃ j < q, j%d = i ∧ y ∈ tile c q S j := by
  constructor
  · intro h
    obtain ⟨⟨⟨j,b⟩,a⟩,u⟩ := mem_iUnion.mp h
    exact ⟨j,b,a,u⟩
  rintro ⟨j,b,a,u⟩
  exact mem_iUnion.mpr ⟨⟨⟨j,b⟩,a⟩,u⟩

public lemma Grouping.family (g : Grouping c q S d x) (s : Level c q S T) (l : i < d) :
    Family (body c) (piece c q S d i) := by
  have : Nonempty {j : Fin q // j.val % d = i} :=
    ⟨⟨⟨i,l.trans_le (Nat.le_of_dvd s.pos g.divides)⟩,Nat.mod_eq_of_lt l⟩⟩
  exact Family.iUnion fun j ↦ tile_family s j.val.isLt.le

public lemma Grouping.connected (g : Grouping c q S d x) (s : Level c q S T) (l : i < d) :
    IsConnected (piece c q S d i) := by
  have t := Nat.mod_eq_of_lt l
  have a := l.trans_le (Nat.le_of_dvd s.pos g.divides)
  obtain ⟨y,b⟩ := (tile_conn s i).1
  refine ⟨⟨y,mem_piece.mpr ⟨i,a,t,b⟩⟩,isPreconnected_iUnion ⟨(quad c)^[i] x,
    mem_iInter.mpr ?_⟩ (fun j ↦ (tile_conn s j.val.val).2)⟩
  intro j
  have b := g.common j.val.isLt
  rw [j.property] at b
  exact b

public theorem Grouping.cycle (g : Grouping c q S d x) (s : Level c q S T) :
    Cycle c d (piece c q S d) := by
  refine ⟨g.pos,mem_piece.mpr ⟨0,s.pos,Nat.zero_mod _,by rw [tile_zero];exact s.critical⟩,
    fun _ l ↦ (g.family s l).finite,fun _ l ↦ g.connected s l,
    fun _ l ↦ (g.family s l).sub,?_,?_⟩
  · intro i _ j _ e
    refine disjoint_left.mpr fun y h r ↦ e ?_
    obtain ⟨a,u,rfl,m⟩ := mem_piece.mp h
    obtain ⟨b,v,rfl,n⟩ := mem_piece.mp r
    exact g.residue u v m n
  intro i _ y a
  obtain ⟨j,l,rfl,b⟩ := mem_piece.mp a
  refine mem_piece.mpr ⟨(1+j)%q,Nat.mod_lt _ s.pos,?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ g.divides,Nat.mod_add_mod,add_comm]
  simpa only [iterate_one] using pushed b 1

/-- The exclusion of short periodic points forces large grouping period,
even for a return with many intersecting translates. -/
public theorem many_pieces (a : InfiniteReturns c) (m : ℕ) :
    ∃ d > m, ∃ E, Cycle c d E := by
  obtain ⟨N,h⟩ := high_periods a m
  obtain ⟨q,b,S,T,s⟩ := frequently_atTop.mp (infinite_iff.mp a) (max N (m+1))
  obtain ⟨d,x,g⟩ := grouping s
  refine ⟨d,?_,_,g.cycle s⟩
  rcases g.marked with e|e
  · omega
  have t : x ∈ tower c q S := ⟨0,s.pos,by rw [tile_zero];exact g.inside⟩
  exact lt_of_not_ge fun l ↦ h.self_of_nhds q (le_trans (le_max_left _ _) b)
    S T s x t d g.pos l e

public theorem unbounded_cycles (a : InfiniteReturns c) :
    ∃ᶠ d : ℕ in atTop, ∃ E, Cycle c d E := by
  refine frequently_atTop.mpr fun m ↦ ?_
  obtain ⟨d,p,w⟩ := many_pieces a m
  exact ⟨d,p.le,w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage
