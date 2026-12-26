module

public import MandelbrotArea.SimpleOrder
public import MandelbrotArea.PostcriticalPartition
public import MandelbrotArea.FatouOrbitJulia
public import MandelbrotArea.PeriodicRoots

/-!
# Saturation of the critical group

Take the closure of the union of the central pullback components.
Every finite stage misses the other groups. A contact at the limit
would put the common marked point of two consecutive tiles in the
closure, contradicting the fan exclusion.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia

variable {c x y z : ℂ} {q d i j n r : ℕ} {S T K A : Set ℂ} {E : ℕ → Set ℂ}

/-- The exclusion of a forward invariant continuum approaching the
common point of tiles cyclically permuted by the return map. -/
@[expose] public def NoFan (c : ℂ) (d : ℕ) : Prop :=
  ∀ {a : ℂ} {A S : Set ℂ} {r : ℕ}, (quad c)^[d] a = a →
    IsPreconnected A → A ⊆ Julia.body c → a ∉ A → a ∈ closure A →
    MapsTo ((quad c)^[d]) A A →
    IsCompact S → IsPreconnected S → S ⊆ Julia.body c → a ∈ S →
    (∃ z ∈ S, z ≠ a) → 1 < r →
    MapsTo (((quad c)^[d])^[r]) S S →
    (∀ n : ℕ, ¬ r ∣ n → ∀ z ∈ S, ((quad c)^[d])^[n] z ∈ S → ((quad c)^[d])^[n] z = a) → False

/-- Close the union only after taking the central component at every stage. -/
@[expose] public def saturation (c : ℂ) (d : ℕ) (S : Set ℂ) : Set ℂ :=
  closure (⋃ n : ℕ, connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' S) 0)

public lemma stage_subset_saturation (c : ℂ) (d : ℕ) (S : Set ℂ) (n : ℕ) :
    connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' S) 0 ⊆ saturation c d S :=
  fun _ h ↦ subset_closure (mem_iUnion.mpr ⟨n,h⟩)

/-- Properties of the central compactum used to construct a restriction. -/
public structure Saturated (c : ℂ) (d : ℕ) (E : ℕ → Set ℂ) (K : Set ℂ) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  full : solid K ⊆ K
  inside : K ⊆ body c
  contains : E 0 ⊆ K
  forward : MapsTo ((quad c)^[d]) K K
  disjoint : ∀ j, 0 < j → j < d → Disjoint K (E j)

/-- Under infinite returns every closed subset of the body is full. -/
public lemma full_in_body (h : InfiniteReturns c) (k : IsClosed K) (sub : K ⊆ body c) :
    solid K ⊆ K := by
  intro y m
  by_contra ne
  have i := interior_mono ((Envelope.mono sub).trans (body_full c)) (room m k ne)
  rw [Recurrence.Fatou.empty_interior h.exceptional_mem.1 (Susceptibility.repelling h)] at i
  exact i

public lemma Cycle.return_piece (e : Cycle c d E) (l : i < d) :
    MapsTo ((quad c)^[d]) (E i) (E i) := by
  intro z hz
  simpa only [Nat.add_mod_right,Nat.mod_eq_of_lt l] using e.move l hz d

private lemma pull_body (h : c ∈ M) (m : (quad c)^[n] z ∈ body c) : z ∈ body c := by
  induction n with
  | zero => exact m
  | succ n ih =>
    rw [iterate_succ_apply'] at m
    exact ih (Recurrence.Fatou.body_pull h m)

private lemma stages (h : InfiniteReturns c) (e : Cycle c d E) :
    let A := ⋃ n : ℕ, connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' E 0) 0
    E 0 ⊆ A ∧ IsConnected A ∧ A ⊆ body c ∧ MapsTo ((quad c)^[d]) A A ∧
      ∀ j, 0 < j → j < d → Disjoint A (E j) := by
  let f := (quad c)^[d]
  let D (n : ℕ) := connectedComponentIn (f^[n] ⁻¹' E 0) 0
  have act : MapsTo f (E 0) (E 0) := e.return_piece e.pos
  have base (n) : E 0 ⊆ D n :=
    (e.connected 0 e.pos).2.subset_connectedComponentIn e.critical (act.iterate n)
  have mem (n) : D n ⊆ f^[n] ⁻¹' E 0 := connectedComponentIn_subset _ _
  have con (n) : IsPreconnected (D n) := isPreconnected_connectedComponentIn
  have u : E 0 ⊆ ⋃ n, D n := (base 0).trans (subset_iUnion D 0)
  refine ⟨u,⟨⟨0,u e.critical⟩,isPreconnected_iUnion
    ⟨0,mem_iInter.mpr fun n ↦ base n e.critical⟩ con⟩,?_,?_,?_⟩
  · intro z a
    obtain ⟨n,m⟩ := mem_iUnion.mp a
    apply pull_body h.exceptional_mem.1 (n := d*n)
    rw [iterate_mul]
    exact e.subset 0 e.pos (mem n m)
  · intro z a
    obtain ⟨n,m⟩ := mem_iUnion.mp a
    refine mem_iUnion.mpr ⟨n,?_⟩
    have p := (e.connected 0 e.pos).2.union (f 0) (act e.critical)
      (show f 0 ∈ f '' D n from ⟨0,base n e.critical,rfl⟩)
      ((con n).image f (cont_point c d).continuousOn)
    have b : E 0 ∪ f '' D n ⊆ f^[n] ⁻¹' E 0 := by
      refine union_subset (act.iterate n) ?_
      rintro _ ⟨y,v,rfl⟩
      change f^[n] (f y) ∈ E 0
      rw [← iterate_succ_apply,iterate_succ_apply']
      exact act (mem n v)
    exact p.subset_connectedComponentIn (Or.inl e.critical) b (Or.inr ⟨z,m,rfl⟩)
  · intro j jp jl
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨n,m⟩ := mem_iUnion.mp a
    exact disjoint_left.mp (e.disjoint 0 e.pos j jl jp.ne) (mem n m)
      ((e.return_piece jl).iterate n b)

private lemma different_label (p : 0 < d) (l : i < q) (qr : q = d*r) (nd : ¬ r ∣ n) :
    (d*n+i)%q ≠ i := by
  intro eq
  have e : d*n+i ≡ 0+i [MOD q] := by
    rw [Nat.ModEq,eq,zero_add,Nat.mod_eq_of_lt l]
  have v := Nat.ModEq.add_right_cancel (Nat.ModEq.refl i) e
  have u : q ∣ d*n := Nat.dvd_of_mod_eq_zero (by simpa only [Nat.ModEq,Nat.zero_mod] using v)
  rw [qr] at u
  exact nd (Nat.dvd_of_mul_dvd_mul_left p u)

/-- Every return of a tile to itself out of phase lands at the common
point. Only forward inclusion of the tile images is needed. -/
private lemma off_phase (s : Level c q S T) (g : Grouping c q S d x)
    (l : i < q) (qr : q = d*r) (a : (quad c)^[i] x ∈ tile c q S i)
    (fix : (quad c)^[d] ((quad c)^[i] x) = (quad c)^[i] x)
    (n : ℕ) (nd : ¬ r ∣ n) (z : ℂ) (m : z ∈ tile c q S i)
    (v : ((quad c)^[d])^[n] z ∈ tile c q S i) :
    ((quad c)^[d])^[n] z = (quad c)^[i] x := by
  have w := pushed a (d*n)
  rw [iterate_mul, (show IsFixedPt ((quad c)^[d]) ((quad c)^[i] x) from fix).iterate n] at w
  have u := pushed m (d*n)
  rw [iterate_mul] at u
  exact thin_pair s (Nat.mod_lt _ s.pos) l (different_label g.pos l qr nd) ⟨u,v⟩ ⟨w,a⟩

/-- A forward invariant full continuum meeting a tile meets its successor.
Intersect it with the union of just these two tiles to force the vertex. -/
private lemma vertex (s : Level c q S T) (h : InfiniteReturns c) (p : 0 < d)
    (l : i < q) (qr : q = d*r) (rp : 1 < r)
    (k : IsCompact K) (co : IsPreconnected K) (sub : K ⊆ body c)
    (act : MapsTo ((quad c)^[d]) K K) (zK : z ∈ K) (m : z ∈ tile c q S i)
    (a : y ∈ tile c q S i) (fix : (quad c)^[d] y = y) : y ∈ K := by
  let j := (d+i)%q
  have jl : j < q := Nat.mod_lt _ s.pos
  have ne : j ≠ i := by
    simpa only [mul_one] using different_label p l qr (n := 1)
      (fun u ↦ rp.not_ge (Nat.le_of_dvd one_pos u))
  have b : y ∈ tile c q S j := by
    have v := pushed a d
    rwa [fix] at v
  have e := tile_family s l.le
  have f := tile_family s jl.le
  have k' := e.finite.union f.finite
  have co' := (tile_conn s i).2.union y a b (tile_conn s j).2
  have t := Envelope.inter k co k' co' (full_in_body h (k.union k').isClosed
    (union_subset sub (union_subset e.sub f.sub)))
  have u := pushed m d
  obtain ⟨w,⟨hw,_⟩,wi,wj⟩ := isPreconnected_closed_iff.mp t
    _ _ e.finite.isClosed f.finite.isClosed inter_subset_right
    ⟨z,⟨zK,.inl m⟩,m⟩ ⟨_,⟨act zK,.inr u⟩,u⟩
  exact (thin_pair s l jl ne.symm ⟨wi,wj⟩ ⟨a,b⟩) ▸ hw

/-- The saturation of the central group misses every other group.
A first contact in the closure would produce the excluded cyclic fan. -/
public theorem Grouping.saturated (g : Grouping c q S d x) (s : Level c q S T)
    (h : InfiniteReturns c) (ne : d ≠ q) (fan : NoFan c d) :
    Saturated c d (piece c q S d) (saturation c d (piece c q S d 0)) := by
  let E := piece c q S d
  let A := ⋃ n : ℕ, connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' E 0) 0
  obtain ⟨base,co,sub,act,dis⟩ := stages h (g.cycle s)
  have bodyK : closure A ⊆ body c :=
    closure_minimal sub (body_compact h.exceptional_mem.1).isClosed
  have k := (body_compact h.exceptional_mem.1).of_isClosed_subset isClosed_closure bodyK
  have next : MapsTo ((quad c)^[d]) (closure A) (closure A) := act.closure (cont_point c d)
  refine ⟨k,co.closure,full_in_body h isClosed_closure bodyK,bodyK,base.trans subset_closure,
    next,?_⟩
  intro j jp jl
  refine disjoint_left.mpr ?_
  intro z zK zj
  obtain ⟨i,l,eq,m⟩ := mem_piece.mp zj
  have per := g.marked.resolve_left ne
  let a := (quad c)^[i] x
  have fix : (quad c)^[d] a = a := (per.apply_iterate i).eq
  have b : a ∈ tile c q S i := by
    have v := g.common l
    rwa [per.iterate_mod_apply i] at v
  have out : a ∉ A := fun t ↦ disjoint_left.mp (dis j jp jl) t
    (mem_piece.mpr ⟨i,l,eq,b⟩)
  obtain ⟨r,qr⟩ := g.divides
  have rp : 1 < r := by
    have v : 0 < d*r := qr ▸ s.pos
    have w : r ≠ 1 := fun u ↦ ne (by rw [qr,u,mul_one])
    exact lt_of_le_of_ne (Nat.pos_of_mul_pos_left v) (Ne.symm w)
  have hit : a ∈ closure A :=
    vertex s h g.pos l qr rp k co.closure.2 bodyK next zK m b fix
  have f := tile_family s l.le
  refine fan (r := r) fix co.2 sub out hit act f.finite (tile_conn s i).2 f.sub b ?_ rp ?_
    (off_phase s g l qr b fix)
  · refine ⟨point c 0 i,⟨0,s.critical,rfl⟩,?_⟩
    intro v
    have w : a ∈ orbitSet c := v ▸ (show point c 0 i ∈ orbitSet c from
      subset_closure ⟨i,rfl⟩)
    exact no_periodic h w g.pos fix
  · rw [← iterate_mul,← qr]
    exact tile_next i

end
end MandelbrotArea.Periods.Renorm.Coverage
