module

public import KB.Exceptional
public import MLC.YzCo
public import MLC.SdH
public import MLC.LitRenA
public import MandelbrotArea.FatouRecurrent

/-!
# Interior nonrenormalizable parameters

Kurik's Yoccoz theorem supplies arbitrarily small open sets whose
frontiers meet M at only finitely many points. Inside M the *whole*
frontier would be finite, impossible in the plane. We check the
renormalization and critical-orbit conventions before applying it.
-/

@[expose] public section
open Set Filter Metric Function MeasureTheory
open scoped Topology

namespace ScienceJournal

open ScienceJournal.MandelbrotArea ScienceJournal.MandelbrotArea.Periods

private theorem chart {φ : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : MLC.Unif φ U a) :
    Renorm.DiskMap φ U := by
  refine ⟨h.diff.analyticOnNhd isOpen_ball, ?_, ?_⟩
  · rw [← h.image]
    exact h.inj.bijOn_image
  intro A hA hsub
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  have h1 := MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj (hsub ht)
  have h2 := (h.diff.analyticAt (isOpen_ball.mem_nhds (hsub ht))).hasStrictDerivAt.map_nhds_eq h1
  rw [← h2]
  exact image_mem_map (hA.mem_nhds ht)

/-- Forget the extra separation and marking information. The two accepted
charts and the critical orbit condition give a return of index p-1. -/
theorem return_of_renorm {c : ℂ} {p : ℕ} (r : MLC.Renorm c p) :
    1 < p ∧ Renorm.HasReturn c (p-1) := by
  rcases r with ⟨hp,U,V,β,hu,hv,su,sv,hcl,hin,hm,hpr,h0,hcrit,hdegree,rest⟩
  have h : MLC.Lit.TopQL c p U V :=
    ⟨hu,hv,su,sv,hcl,hin,hm,hpr,h0,hcrit,hdegree⟩
  have hp' : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  obtain ⟨⟨φ,ψ,hφ,hψ,hs⟩,_⟩ := MLC.LitRen.ql_of_top MLC.Sd.riemannMapping hp' h
  refine ⟨hp, U, V, ?_⟩
  rw [Nat.sub_add_cancel hp']
  exact ⟨⟨hu,hv,hcl,hin,fun z _ => (MLC.Pseudo.f_iter_diff c p).analyticAt z,
    hm,hpr,φ,ψ,chart hφ,chart hψ,hφ.zero,hs⟩,
    MLC.LitRen.zero_mem_Kf MLC.Sd.riemannMapping hp' h rest.1⟩

private theorem repelling {c : ℂ} (he : c ∈ exceptional) (hn : ¬Indifferent c) :
    _root_.MandelbrotArea.Periods.Repelling c := by
  rw [exceptional_eq] at he
  apply _root_.MandelbrotArea.Periods.repelling_of_exceptional he
  intro h
  obtain ⟨n, z, hz, hd⟩ := mem_iUnion.mp h
  obtain ⟨e, d⟩ := _root_.MandelbrotArea.Periods.state c z (n+1)
  exact hn ⟨n+1,z,Nat.succ_pos _,e.symm.trans hz,(congrArg norm d.deriv).trans hd⟩

theorem mrep {c : ℂ} (he : c ∈ exceptional) (hn : ¬Indifferent c)
    (hr : CriticalRecurrent c) : c ∈ MLC.Fib.Mrep := by
  have h := repelling he hn
  refine ⟨?_, ?_, ?_⟩
  · change Bornology.IsBounded (range fun n : ℕ => (MLC.f c)^[n] 0)
    rw [isBounded_iff_forall_norm_le]
    simp only [Set.forall_mem_range]
    exact he.1
  · intro n hn z hz
    obtain ⟨e, d⟩ := _root_.MandelbrotArea.Periods.state c z n
    have D := (congrArg norm d.deriv).symm
    exact lt_of_lt_of_eq (h n hn z (e.trans hz)) D
  intro hf
  let D := range (fun i : ℕ => (quad c)^[i+1] 0)
  have df : D.Finite := hf.subset (by rintro _ ⟨i, rfl⟩; exact ⟨i+1,rfl⟩)
  have h0 : (0:ℂ) ∉ D := by
    rintro ⟨i, eq⟩
    change (quad c)^[i+1] 0 = 0 at eq
    rw [iterate_succ_apply, show quad c 0 = c by simp [quad]] at eq
    exact _root_.MandelbrotArea.Periods.Renorm.Recurrence.Fatou.no_hit h i eq
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp df.isClosed.isOpen_compl 0 h0
  obtain ⟨n, hn, hsmall⟩ := frequently_atTop.mp (hr ε hε) 1
  exact hs (mem_ball_zero_iff.mpr hsmall) ⟨n-1, by simp only [Nat.sub_add_cancel hn]⟩

private theorem trap_frontier {U : Set ℂ} {d : ℂ} (ho : IsOpen U) (hd : d ∈ U)
    (hk : IsCompact (closure U)) : (frontier U).Infinite := by
  intro h
  have hpc := (h.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected
  obtain ⟨x,hx⟩ := Set.nonempty_compl.mpr hk.ne_univ
  have hdd : d ∉ frontier U := fun v => v.2 (ho.interior_eq.symm ▸ hd)
  have hxx : x ∉ frontier U := fun v => hx v.1
  obtain ⟨y, hy, hf⟩ := hpc.inter_frontier_nonempty (V := U) ⟨d,hdd,hd⟩
    ⟨x,hxx,fun h => hx (subset_closure h)⟩
  exact hy hf

/-- Pointwise exclusion, stronger than a null-set conclusion. -/
theorem no_interior {c : ℂ} (he : c ∈ exceptional) (hi : c ∈ interior M)
    (hr : NoRenormalization c) (hc : CriticalRecurrent c) (hn : ¬Indifferent c) : False := by
  have hnr : ∀ p, ¬ MLC.Renorm c p := by
    intro p hp
    obtain ⟨h, r⟩ := return_of_renorm hp
    exact hr (p-1) (by omega) r
  obtain ⟨Θ,W,α,_,_,ht⟩ := MLC.Yoc.traps (mrep he hn hc) hnr
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨m, hsub, _, hcomp, hop, hmem, hfin⟩ := ht δ hδ
  refine trap_frontier hop hmem hcomp (hfin.subset fun z hz => ⟨?_,hz⟩)
  change Bornology.IsBounded (range fun n : ℕ => (MLC.f z)^[n] 0)
  rw [isBounded_iff_forall_norm_le]
  simp only [Set.forall_mem_range]
  exact hball (hsub (frontier_subset_closure hz))

theorem interior_null :
    MeasureTheory.volume {c : ℂ | c ∈ MandelbrotArea.Periods.exceptional ∧
    c ∈ interior MandelbrotArea.M ∧
    MandelbrotArea.Periods.NoRenormalization c ∧
    MandelbrotArea.Periods.CriticalRecurrent c ∧
    ¬ MandelbrotArea.Periods.Indifferent c} = 0 := by
  have h : {c : ℂ | c ∈ exceptional ∧ c ∈ interior M ∧ NoRenormalization c ∧
      CriticalRecurrent c ∧ ¬ Indifferent c} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro c ⟨he,hi,hr,hc,hn⟩
    exact no_interior he hi hr hc hn
  rw [h, measure_empty]

end ScienceJournal
