module

public import KB.RateSheet
public import KB.RateRigidity

/-! # The test patch and the limiting obstruction -/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases.Landing

variable {c : ℂ} {P : Phases c} {H : P.Landing} (D : H.Profile)

theorem Profile.sheets :
    ∃ B : Set ℂ, B.Nonempty ∧ Nonempty (Sheet B P.clearance (fun i => (D.F i).X) D.X) ∧
      Nonempty (Sheet B P.clearance (fun i => (D.F i).Y) D.Y) := by
  let A := ball (0 : ℂ) (P.clearance/4)
  have hp := P.clearance_pos
  have h0 : (0 : ℂ) ∈ A := mem_ball_self (by positivity)
  have ht := D.dy.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
  have hs : A ∩ {z | D.Y z ≠ 0} ∈ 𝓝 (0 : ℂ) := inter_mem
    (isOpen_ball.mem_nhds h0) (ht.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds D.y0))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  let z : ℂ := ((r/2 : ℝ) : ℂ)
  have hne : z ≠ 0 := by unfold z; exact_mod_cast (half_pos hr).ne'
  have hz : z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have hnb : ball (0:ℂ) r ∩ {w : ℂ | w ≠ 0} ∈ 𝓝 z :=
    inter_mem (isOpen_ball.mem_nhds hz) (isClosed_singleton.isOpen_compl.mem_nhds hne)
  obtain ⟨s, hs, hb⟩ := Metric.mem_nhds_iff.mp hnb
  have hsub : ball z s ⊆ A := fun _ h => (hr' (hb h).1).1
  have hfull : ball z s ⊆ ball 0 P.clearance :=
    hsub.trans (ball_subset_ball (by linarith))
  refine ⟨ball z s, ⟨z, mem_ball_self hs⟩,
    exists_sheet hs hp D.pos hsub (fun i => (D.F i).dx) (fun i => (D.F i).ix)
      ?_ (fun i => by rw [(D.F i).x0, norm_zero]; exact D.pos.le)
      (fun i => (D.F i).xs) D.tx D.dx ?_,
    exists_sheet hs hp D.pos hsub (fun i => (D.F i).dy) (fun i => (D.F i).iy)
      ?_ (fun i => (D.F i).yb) (fun i => (D.F i).ys) D.ty D.dy
      (fun _ h => (hr' (hb h).1).2)⟩
  · intro i u hu e
    exact (hb hu).2 ((D.F i).ix (hfull hu) (mem_ball_self hp)
      (e.trans (D.F i).x0.symm))
  · intro u hu e
    exact (hb hu).2 (D.ix (hsub hu) h0 (e.trans D.x0.symm))
  · intro i u hu e
    exact P.opposite_ne _ (hfull hu) ((P.tail_at_zero (D.C.n i)).symm.trans
      ((congrArg (P.tailPoly (D.C.n i)) e).symm.trans ((D.F i).yt u (hfull hu))))

def amplitude (H : P.Landing) := H.S.q (H.V 0) * deriv H.V 0 ^ 2 / 4

theorem amplitude_ne (H : P.Landing) : H.amplitude ≠ 0 := by
  have h := norm_pos_iff.mp (MLC.koebe.deriv_ne H.pos H.diff H.one)
  exact div_ne_zero (mul_ne_zero H.nz (pow_ne_zero _ h)) (by norm_num)

def coeffLimit (H : P.Landing) (U : ℂ → ℂ) (z : ℂ) :=
  H.amplitude * deriv U z ^ 2 / U z

theorem Profile.incompatible {B : Set ℂ} (hne : B.Nonempty)
    (S : Sheet B P.clearance (fun i => (D.F i).X) D.X)
    (T : Sheet B P.clearance (fun i => (D.F i).Y) D.Y)
    (he : ∀ z ∈ B, triangleLoss (H.coeffLimit D.X z) (H.coeffLimit D.Y z) = 0) :
    False := by
  let A := ball (0:ℂ) (P.clearance / 4)
  have hp := P.clearance_pos
  have hr : 0 < P.clearance/4 := by positivity
  have h0 : (0:ℂ) ∈ A := mem_ball_self hr
  have hd := norm_pos_iff.mp (MLC.koebe.deriv_ne hr D.dx D.ix)
  have hx := D.dx.analyticOnNhd isOpen_ball
  have hy := D.dy.analyticOnNhd isOpen_ball
  have hf : AnalyticOnNhd ℂ (fun z => H.amplitude * deriv D.X z ^ 2) A :=
    fun z hz => analyticAt_const.mul ((hx.deriv z hz).pow 2)
  have hg : AnalyticOnNhd ℂ (fun z => H.amplitude * deriv D.Y z ^ 2) A :=
    fun z hz => analyticAt_const.mul ((hy.deriv z hz).pow 2)
  have H₀ := eq_zero_of_triangleLoss_div_eq_zero (convex_ball _ _).isPreconnected h0
    hf hg hx hy (mul_ne_zero H.amplitude_ne (pow_ne_zero _ hd)) D.x0 D.y0
    S.openB S.sub S.nz T.nz he
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hsub⟩ := isOpen_iff.mp isOpen_ball z (S.sub hz)
  have hn := norm_pos_iff.mp (MLC.koebe.deriv_ne hr (D.dy.mono hsub) (D.iy.mono hsub))
  exact mul_ne_zero H.amplitude_ne (pow_ne_zero 2 hn) (H₀ z hz)

end MandelbrotArea.Kurik.Rate.Phases.Landing
