import KB.Consequences
import KB.MarkedCover
import Straighten

/-!
# Finite transfer from the checked straightening construction

We use the local null-pullback theorem from the proof of fixed-target
straightening, including its conjugacy on an open neighborhood. The
entries 2397 and 2402 are not hypotheses of this file.
-/

open Set Filter Metric Function MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Renorm.Transfer

open Quasiconformal Parapuzzle

private theorem exceptional_eq :
    HolomorphicBeltrami.exceptional = exceptional := by
  have orbits (c z : ℂ) (n : ℕ) : HolomorphicBeltrami.orbit c z n = orbit c z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [orbit, HolomorphicBeltrami.orbit, ih]
      rfl
  have att : HolomorphicBeltrami.attracting = attracting := by
    unfold HolomorphicBeltrami.attracting attracting
    congr 1
    funext n
    unfold HolomorphicBeltrami.test test
    simp only [orbits]
  unfold HolomorphicBeltrami.exceptional exceptional
  rw [att]
  rfl

def baseSet := {c : ℂ | c ∈ exceptional ∧ ∀ n : ℕ, 0 < n → ¬ HasReturn c n}

private theorem to_base {b y : ℂ} {n : ℕ} {U V : Set ℂ} {H : ℂ ≃ₜ ℂ}
    (hb : b ∈ exceptional) (hm : MaximalReturn b n)
    (q : QuadraticLike ((quad b)^[n+1]) U V) (h0 : 0 ∈ filled ((quad b)^[n+1]) U)
    (a : Gluing.Principal ((quad b)^[n+1]) U y H) : y ∈ baseSet := by
  obtain ⟨N,o,k,t,e⟩ := a.near
  constructor
  · rw [← exceptional_eq] at hb ⊢
    exact HolomorphicBeltrami.hybrid_straightening_preserves_exceptional
      (c := b) (c' := y) (N := n) (Gluing.translate q) hb h0 o k t a.zero a.conformal e a.image
  intro m hm' ret
  obtain ⟨A,T,qy,h⟩ := ret
  have sub : {w : ℂ | ∃ R : ℝ, ∀ i : ℕ, ‖(quad y)^[i] w‖ ≤ R} ⊆ H '' N :=
    a.image.symm.subset.trans (image_mono k)
  have more := multiply (Nat.succ_pos n) (Nat.succ_pos m) a.zero o sub e qy h
  refine hm.2 ((n+1)*(m+1)-1) ?_ more
  have hlt : n+1 < (n+1)*(m+1) := by
    simpa only [mul_one] using (Nat.mul_lt_mul_of_pos_left (show 1 < m+1 by omega) (Nat.succ_pos n))
  omega

theorem maximal_zero (base : volume baseSet = 0) (n : ℕ) :
    volume {b : ℂ | b ∈ exceptional ∧ MaximalReturn b n} = 0 := by
  apply maximal_null
  intro c B T r hr bo ot bk j hs
  obtain ⟨χ,sol,null⟩ := Gluing.null_pullback (n := n) (a := c) hr bo ot bk j hs
  refine measure_mono_null ?_ (null baseSet base)
  rintro b ⟨hball,hb,hm,h0⟩
  obtain ⟨H,a⟩ := sol b hball
  exact ⟨hball,h0,to_base hb hm (hs b hball).2 h0 a⟩

theorem finite (base : volume baseSet = 0) :
    volume {c : ℂ | c ∈ exceptional ∧ ¬ InfiniteReturns c} = 0 := by
  refine measure_mono_null ?_ (measure_union_null base
    (measure_iUnion_null (maximal_zero base)))
  rintro c ⟨he,hf⟩
  rcases finitely_renormalizable_dichotomy hf with h|⟨n,h⟩
  · exact Or.inl ⟨he,fun k _ => h k⟩
  exact Or.inr (mem_iUnion.mpr ⟨n,he,h⟩)

end MandelbrotArea.Periods.Renorm.Transfer

namespace ScienceJournal
open ScienceJournal.MandelbrotArea ScienceJournal.MandelbrotArea.Periods

private theorem returns_from_project {c : ℂ} {n : ℕ}
    (h : _root_.MandelbrotArea.Periods.Renorm.HasReturn c n) : Renorm.HasReturn c n := by
  obtain ⟨U,V,H,h0⟩ := h
  refine ⟨U,V,⟨H.open_source,H.open_target,H.relatively_compact,H.inside,
    H.analytic,H.maps,H.proper,?_⟩,h0⟩
  obtain ⟨φ,ψ,f,g,e,s⟩ := H.degree_two
  exact ⟨φ,ψ,⟨f.analytic,f.bij,f.openImage⟩,⟨g.analytic,g.bij,g.openImage⟩,e,s⟩

private theorem returns_to_project_one {c : ℂ} {n : ℕ} (h : Renorm.HasReturn c n) :
    _root_.MandelbrotArea.Periods.Renorm.HasReturn c n := by
  obtain ⟨U,V,H,h0⟩ := h
  refine ⟨U,V,⟨H.open_source,H.open_target,H.relatively_compact,H.inside,
    H.analytic,H.maps,H.proper,?_⟩,h0⟩
  obtain ⟨φ,ψ,f,g,e,s⟩ := H.degree_two
  exact ⟨φ,ψ,⟨f.analytic,f.bij,f.openImage⟩,⟨g.analytic,g.bij,g.openImage⟩,e,s⟩

/-- The verbatim finite-transfer statement. -/
theorem finite_transfer :
    MeasureTheory.volume {c : ℂ | c ∈ MandelbrotArea.Periods.exceptional ∧
    MandelbrotArea.Periods.NoRenormalization c} = 0 →
  MeasureTheory.volume {c : ℂ | c ∈ MandelbrotArea.Periods.exceptional ∧
    ¬ MandelbrotArea.Periods.Renorm.InfiniteReturns c} = 0 := by
  intro base
  have hb : volume _root_.MandelbrotArea.Periods.Renorm.Transfer.baseSet = 0 := by
    refine measure_mono_null ?_ base
    rintro c ⟨he,hc⟩
    rw [← exceptional_eq] at he
    exact ⟨he,fun n hn e => hc n hn (returns_to_project_one e)⟩
  refine measure_mono_null ?_ (_root_.MandelbrotArea.Periods.Renorm.Transfer.finite hb)
  rintro c ⟨he,hf⟩
  rw [exceptional_eq] at he
  exact ⟨he,fun r => hf (r.mono fun _ h => returns_from_project h)⟩

end ScienceJournal
#print axioms ScienceJournal.finite_transfer
