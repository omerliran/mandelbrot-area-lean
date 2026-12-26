module

public import KB.InfiniteCoverage
public import MLC.TnDA
public import MLC.McMB
import Compat.AreaImports

/-!
# A common target and a fixed source buffer for a return

For nearby parameters the *whole* part of the preimage in the buffer
is the continued quadratic-like source. To exclude extra sheets we keep
the last n iterates injective over a compact neighborhood of the image
of the buffer by the first iterate.
-/

@[expose] public section
open Set Filter Metric Function MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Renorm.Transfer

variable {n : ℕ} {c : ℂ} {U V : Set ℂ}

theorem diskMap {φ : ℂ → ℂ} {a : ℂ} (h : MLC.Unif φ U a) : DiskMap φ U := by
  refine ⟨h.diff.analyticOnNhd isOpen_ball, ?_, ?_⟩
  · rw [← h.image]
    exact h.inj.bijOn_image
  exact fun A hA ha => MLC.Two.open_image' isOpen_ball h.diff h.inj hA ha

theorem of_ql {p : ℕ} (h : MLC.HC.QL (MLC.f c)^[p] U V) :
    QuadraticLike ((quad c)^[p]) U V := by
  obtain ⟨a,b,_,_,d,e,m,r,_⟩ := MLC.Lit.topQL (c := c) (p := p) h
  obtain ⟨⟨φ,ψ,x,y,s⟩,_⟩ := h
  exact ⟨a,b,d,e,fun z _ => (MLC.Pseudo.f_iter_diff c p).analyticAt z,m,r,
    φ,ψ,diskMap x,diskMap y,x.zero,s⟩

theorem onto {g : ℂ → ℂ} (h : QuadraticLike g U V) : SurjOn g U V := by
  obtain ⟨φ,ψ,a,b,_,s⟩ := h.degree_two
  intro y hy
  obtain ⟨w, hw, rfl⟩ := b.bij.surjOn hy
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  have hzd : z ∈ disk := by
    rw [disk, mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [← norm_pow,hz,one_pow]
    exact mem_ball_zero_iff.mp hw
  exact ⟨φ z, a.bij.mapsTo hzd, by rw [s z hzd,hz]⟩

/-- Shrink a compact inclusion once. -/
theorem buffer {K G : Set ℂ} (hk : IsCompact K) (hg : IsOpen G) (h : K ⊆ G) :
    ∃ B, IsOpen B ∧ K ⊆ B ∧ IsCompact (closure B) ∧ closure B ⊆ G := by
  obtain ⟨L,hL,hi,hs⟩ := exists_compact_between hk hg h
  have t := closure_minimal (interior_subset (s := L)) hL.isClosed
  exact ⟨interior L,isOpen_interior,hi,hL.of_isClosed_subset isClosed_closure t,t.trans hs⟩

/-- The last n iterates remain injective on the moving first image
of the buffer, even though the first map is branched. -/
theorem last_steps {B : Set ℂ} (q : QuadraticLike ((quad c)^[n+1]) U V)
    (k : IsCompact (closure B)) (h : closure B ⊆ U) :
    ∀ᶠ b in 𝓝 c, InjOn ((quad b)^[n]) (quad b '' B) := by
  let D := quad c '' U
  have op : IsOpenMap (quad c) := by
    change IsOpenMap (MLC.f c)
    simpa using MLC.Pseudo.isOpenMap_iter c 1
  have d : IsOpen D := op _ q.open_source
  have inj : InjOn ((quad c)^[n]) D := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    have eq : (quad c)^[n+1] x = (quad c)^[n+1] y := by
      rw [iterate_succ_apply,iterate_succ_apply]; exact e
    have ht := MLC.Lit.topQL (c := c) (p := n+1) (Coverage.kurik_ql q)
    rcases MLC.LitRen.top_pm (Nat.succ_pos _) ht hx hy eq with rfl|rfl
    · rfl
    · simp [quad]
  have fc : Continuous (quad c) := by unfold quad; fun_prop
  obtain ⟨J,kj,hj,t⟩ := exists_compact_between (k.image fc) d (image_mono h)
  have ev : ∀ᶠ b in 𝓝 c, ∀ z ∈ closure B, quad b z ∈ interior J := by
    apply k.eventually_forall_of_forall_eventually
    intro z hz
    exact (show Continuous (fun p : ℂ × ℂ => quad p.1 p.2) by unfold quad; fun_prop).continuousAt
      (isOpen_interior.mem_nhds (hj (mem_image_of_mem _ hz)))
  filter_upwards [MLC.Tn.inj_near (c := c) (m := n) d inj kj t, ev] with b j m
  refine j.mono ?_
  rintro _ ⟨z,hz,rfl⟩
  exact interior_subset (m z (subset_closure hz))

/-- The original component selected by a fixed open buffer contains every
preimage in that buffer. -/
theorem identify {b : ℂ} {B W T : Set ℂ} (q : QuadraticLike ((quad b)^[n+1]) W T)
    (hw : W ⊆ B) (j : InjOn ((quad b)^[n]) (quad b '' B)) :
    B ∩ ((quad b)^[n+1]) ⁻¹' T = W := by
  refine Subset.antisymm ?_ (fun _ hz => ⟨hw hz, q.maps hz⟩)
  rintro x ⟨hx,ht⟩
  obtain ⟨y,hy,e⟩ := onto q ht
  rw [iterate_succ_apply,iterate_succ_apply] at e
  have p := j (mem_image_of_mem _ (hw hy)) (mem_image_of_mem _ hx) e
  rw [quad,quad,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at p
  rcases p with rfl|p
  · exact hy
  · rw [show x = -y by rw [p,neg_neg]]
    exact q.neg_source (Nat.succ_pos _) hy

/-- Persistence with exactly the fixed-target source required for straightening.
The filled set of the central parameter is contained in the fixed buffer. -/
theorem persistent (q : QuadraticLike ((quad c)^[n+1]) U V)
    (h0 : 0 ∈ filled ((quad c)^[n+1]) U) :
    ∃ B T : Set ℂ, IsOpen B ∧ IsOpen T ∧ IsCompact (closure B) ∧ closure B ⊆ T ∧
      filled ((quad c)^[n+1]) U ⊆ B ∧
      ∀ᶠ b in 𝓝 c, closure (B ∩ ((quad b)^[n+1]) ⁻¹' T) ⊆ B ∧
        QuadraticLike ((quad b)^[n+1]) (B ∩ ((quad b)^[n+1]) ⁻¹' T) T := by
  let F := (MLC.f c)^[n+1]
  let E := U ∩ F ⁻¹' U
  have q0 : MLC.HC.QL F U V := Coverage.kurik_ql q
  have qe : MLC.HC.QL F E U := q0.pull (h0 1)
  have ee : MLC.HC.Kf F E = MLC.HC.Kf F U :=
    MLC.McM.mcm511 F U V E U q0 qe inter_subset_left
  have ec : IsConnected (MLC.HC.Kf F E) := by
    rw [ee]
    exact q.connected (MLC.Pseudo.f_iter_diff c (n+1)).continuous
      (MLC.Pseudo.isOpenMap_iter c (n+1)) h0
  have ez : 0 ∈ MLC.HC.Kf F E := by rw [ee]; exact h0
  obtain ⟨A,T,W,ha,qa,hw,_,upper⟩ := MLC.Tn.persist c (n+1) E U (Nat.succ_pos _) qe ez ec
  have e : MLC.HC.Kf F A = MLC.HC.Kf F U :=
    MLC.McM.mcm511 F U V A T q0 qa (ha.trans inter_subset_left)
  have hc : closure A ⊆ U := (closure_mono ha).trans qe.2.2
  have ht := (of_ql (c := c) (p := n+1) qa).open_target
  obtain ⟨B,bo,ab,bk,bt⟩ := buffer qa.2.1 (q.open_source.inter ht) (subset_inter hc qa.2.2)
  obtain ⟨P,po,ap,_,pb⟩ := buffer qa.2.1 bo ab
  refine ⟨B,T,bo,ht,bk,bt.trans inter_subset_right,?_,?_⟩
  · intro z hz
    have hz' : z ∈ MLC.HC.Kf F A := by rw [e]; exact hz
    exact ab (subset_closure (hz' 0))
  filter_upwards [hw,upper P po ap,last_steps q bk (bt.trans inter_subset_left)] with b qb hb hj
  have w : closure (W b) ⊆ B := (closure_mono hb).trans pb
  have qs := of_ql (c := b) (p := n+1) qb
  rw [identify qs (subset_closure.trans w) hj]
  exact ⟨w,qs⟩

end MandelbrotArea.Periods.Renorm.Transfer
