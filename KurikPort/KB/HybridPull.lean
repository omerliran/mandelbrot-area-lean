module

public import KB.ReturnBuffer
public import MandelbrotArea.TrappingPhase
public import MLC.SdH
public import MLC.LitRenA
import Compat.AreaImports

/-!
# Pulling back a return by a topological conjugacy

The conjugacy need not be holomorphic off the little filled set. At a
noncritical point local injectivity is preserved by a homeomorphism.
For the source polynomial this suffices for nonvanishing derivative.
The Riemann mapping theorem then recovers the holomorphic disk charts.
-/

@[expose] public section
open Set Filter Metric Function MeasureTheory
open scoped Topology
namespace MandelbrotArea.Periods.Renorm.Transfer

variable {p q : ℕ} {b y : ℂ} {U V : Set ℂ} {H : ℂ ≃ₜ ℂ}

private theorem simply (h : IsSimplyConnected U) :
    IsSimplyConnected (H ⁻¹' U) := by
  let e : (H ⁻¹' U : Set ℂ) ≃ₜ U :=
    { toFun := fun z => ⟨H z, z.2⟩
      invFun := fun z => ⟨H.symm z, show H (H.symm z) ∈ U by rw [H.apply_symm_apply]; exact z.2⟩
      left_inv := fun z => Subtype.ext (H.symm_apply_apply z)
      right_inv := fun z => Subtype.ext (H.apply_symm_apply z)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := h.simplyConnectedSpace
  exact e.toHomotopyEquiv.simplyConnectedSpace

private theorem crit {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (ho : IsOpen U)
    (h : ∀ z, H z ∈ U → H (F z) = G (H z))
    {x : ℂ} (hx : H x ∈ U) (hn : deriv G (H x) ≠ 0) :
    deriv F x ≠ 0 := by
  have inv := (hG.analyticAt (H x)).hasStrictDerivAt.eventually_left_inverse hn
  obtain ⟨W,hw,ow,mw⟩ := _root_.mem_nhds_iff.mp (inv.and (ho.eventually_mem hx))
  refine MLC.Koebe.deriv_ne_zero_of_injOn (ow.preimage H.continuous) hF.differentiableOn ?_
    (show x ∈ H ⁻¹' W from mw)
  intro a ha b hb e
  have eq := (h a (hw ha).2).symm.trans ((congrArg H e).trans (h b (hw hb).2))
  apply H.injective
  exact (hw ha).1.symm.trans (by rw [eq]; exact (hw hb).1)

/-- Retain the topological data of the second return under the conjugacy. -/
theorem pull_top (h : MLC.Lit.TopQL y q U V) (z : H 0 = 0)
    (e : ∀ x, H x ∈ U → H ((quad b)^[p] x) = (quad y)^[q] (H x)) :
    MLC.Lit.TopQL b p (H ⁻¹' U) (H ⁻¹' V) := by
  obtain ⟨u,v,s,t,k,i,m,r,o,a,d⟩ := h
  have pr (A : Set ℂ) :
      H ⁻¹' U ∩ (MLC.f b)^[p] ⁻¹' A =
        H ⁻¹' (U ∩ (MLC.f y)^[q] ⁻¹' (H '' A)) := by
    ext x
    change (H x ∈ U ∧ (quad b)^[p] x ∈ A) ↔
      (H x ∈ U ∧ (quad y)^[q] (H x) ∈ H '' A)
    refine and_congr_right fun hx => ?_
    rw [← e x hx, H.injective.mem_set_image]
  refine ⟨u.preimage H.continuous,v.preimage H.continuous,simply s,simply t,?_,?_,?_,?_,
    show H 0 ∈ U by rwa [z],?_,?_⟩
  · rw [← H.preimage_closure, ← H.image_symm]
    exact k.image H.symm.continuous
  · rw [← H.preimage_closure]
    exact preimage_mono i
  · intro x hx
    change H ((quad b)^[p] x) ∈ V
    rw [e x hx]
    exact m hx
  · intro A ha ka
    rw [pr, ← H.image_symm]
    exact (r _ (image_subset_iff.mpr ha) (ka.image H.continuous)).image H.symm.continuous
  · intro x hx dx
    by_contra ne
    have nn : deriv (MLC.f y)^[q] (H x) ≠ 0 :=
      fun dy => ne (H.injective ((a _ hx dy).trans z.symm))
    exact crit (MLC.Pseudo.f_iter_diff b p) (MLC.Pseudo.f_iter_diff y q) u e hx nn dx
  intro w hw
  rw [pr, ← H.image_symm, H.symm.injective.injOn.encard_image, image_singleton]
  exact d _ hw

/-- Transfer a nonescaping critical orbit too. -/
theorem pull_ql (hp : 0 < p) (h : MLC.HC.QL (MLC.f y)^[q] U V)
    (h0 : 0 ∈ filled ((quad y)^[q]) U) (z : H 0 = 0)
    (e : ∀ x, H x ∈ U → H ((quad b)^[p] x) = (quad y)^[q] (H x)) :
    QuadraticLike ((quad b)^[p]) (H ⁻¹' U) (H ⁻¹' V) ∧
      0 ∈ filled ((quad b)^[p]) (H ⁻¹' U) := by
  have ht := pull_top (MLC.Lit.topQL (c := y) (p := q) h) z e
  refine ⟨of_ql (c := b) (p := p) (MLC.LitRen.ql_of_top MLC.Sd.riemannMapping hp ht), ?_⟩
  have it (k : ℕ) : H (((quad b)^[p])^[k] 0) = ((quad y)^[q])^[k] 0 := by
    induction k with
    | zero => exact z
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply',e _ (by rw [ih]; exact h0 k),ih]
  exact fun k => show H (((quad b)^[p])^[k] 0) ∈ U by rw [it]; exact h0 k

/-- Restrict the second return until the first q iterates lie in the
conjugacy neighborhood. This incurs no assumption on its geometry. -/
theorem multiply {N : Set ℂ} (hp : 0 < p) (hq : 0 < q)
    (z : H 0 = 0) (o : IsOpen N)
    (hn : {w : ℂ | ∃ R : ℝ, ∀ i : ℕ, ‖(quad y)^[i] w‖ ≤ R} ⊆ H '' N)
    (e : ∀ x ∈ N, H ((quad b)^[p] x) = quad y (H x))
    (hy : QuadraticLike ((quad y)^[q]) U V) (hy0 : 0 ∈ filled ((quad y)^[q]) U) :
    HasReturn b (p*q-1) := by
  let S := ⋂ i : Fin q, ((quad y)^[i.val]) ⁻¹' (H '' N)
  have so : IsOpen S := isOpen_iInter_of_finite (fun i =>
    (H.isOpenMap _ o).preimage (MLC.Pseudo.f_iter_diff y i.val).continuous)
  have sub : filled ((quad y)^[q]) U ⊆ S := by
    obtain ⟨R,hr⟩ := orbit_bound (c := y) hq hy.relatively_compact
    intro w hw
    refine mem_iInter.mpr fun i => hn ⟨R,fun k => ?_⟩
    rw [← iterate_add_apply]
    exact hr w (fun j => subset_closure (hw j)) _
  obtain ⟨A,T,hA,ha,hs⟩ := (Coverage.kurik_ql hy).deep hy0 so sub
  have h0 : 0 ∈ filled ((quad y)^[q]) A := by
    intro k
    apply hs
    intro j
    rw [← iterate_add_apply]
    exact hy0 (j+k)
  have eq (x : ℂ) (hx : H x ∈ A) :
      H ((quad b)^[p*q] x) = (quad y)^[q] (H x) := by
    have act (k : ℕ) (hk : k ≤ q) :
        H (((quad b)^[p])^[k] x) = (quad y)^[k] (H x) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hk)
        have ht : (quad y)^[k] (H x) ∈ H '' N :=
          mem_iInter.mp (ha (subset_closure hx)).1 ⟨k,hk⟩
        rw [← ih',H.injective.mem_set_image] at ht
        rw [iterate_succ_apply', iterate_succ_apply', e _ ht, ih']
    rw [iterate_mul]
    exact act q le_rfl
  have hpos := Nat.mul_pos hp hq
  refine ⟨H ⁻¹' A, H ⁻¹' T, ?_⟩
  rw [Nat.sub_add_cancel hpos]
  exact pull_ql hpos hA h0 z eq

end MandelbrotArea.Periods.Renorm.Transfer
