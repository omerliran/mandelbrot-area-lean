module

public import KB.RateCut

/-! # A simultaneous limit for the two regular tails -/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem locally_subseq {U : ℕ → ℂ → ℂ} {V : ℂ → ℂ} {B : Set ℂ} {φ : ℕ → ℕ}
    (h : TendstoLocallyUniformlyOn U V atTop B) (hp : StrictMono φ) :
    TendstoLocallyUniformlyOn (U ∘ φ) V atTop B := by
  intro u hu z hz
  obtain ⟨W, hW, hh⟩ := h u hu z hz
  exact ⟨W, hW, hp.tendsto_atTop.eventually hh⟩

namespace Phases.Landing

variable {c : ℂ} {P : Phases c} {H : P.Landing}

def Cut.subseq (C : H.Cut) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : H.Cut :=
  ⟨C.K, C.r, C.φ ∘ ψ, C.n ∘ ψ, C.θ ∘ ψ, C.pos, C.le, C.mono.comp hψ,
    fun i => C.maps (ψ i), fun i => C.time (ψ i), fun i => C.power (ψ i), fun i => C.scale (ψ i),
    C.small.comp hψ.tendsto_atTop, C.loss.comp hψ.tendsto_atTop⟩

structure Profile (H : P.Landing) where
  C : H.Cut
  B : ℝ
  pos : 0 < B
  F : ∀ i, P.Branches (C.n i) B
  X : ℂ → ℂ
  Y : ℂ → ℂ
  dx : DifferentiableOn ℂ X (ball 0 (P.clearance/4))
  dy : DifferentiableOn ℂ Y (ball 0 (P.clearance/4))
  ix : InjOn X (ball 0 (P.clearance/4))
  iy : InjOn Y (ball 0 (P.clearance/4))
  tx : TendstoLocallyUniformlyOn (fun i => (F i).X) X atTop (ball 0 (P.clearance/4))
  ty : TendstoLocallyUniformlyOn (fun i => (F i).Y) Y atTop (ball 0 (P.clearance/4))
  x0 : X 0 = 0
  y0 : Y 0 ≠ 0

theorem profile (H : P.Landing) : Nonempty H.Profile := by
  obtain ⟨C⟩ := H.select_cut
  obtain ⟨B, hb, ⟨F⟩⟩ := P.uniform_branches
  let f := fun i => F (C.n i)
  have h := P.clearance_pos
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (P.clearance/4) := mem_ball_self (by positivity)
  obtain ⟨φ, X, hp, dx, ix, tx⟩ := inverse_chart_limit (U := fun i => (f i).X)
    h (one_div_pos.mpr hb) (fun i => (f i).dx) (fun i => (f i).ix)
    (B := B) (fun i => by rw [(f i).x0, norm_zero]; exact hb.le)
    (fun i => (f i).xr) (fun i => (f i).xs)
  obtain ⟨ψ, Y, hq, dy, iy, ty⟩ := inverse_chart_limit (U := fun i => (f (φ i)).Y)
    h (one_div_pos.mpr hb) (fun i => (f _).dy) (fun i => (f _).iy)
    (fun i => (f _).yb) (fun i => (f _).yr) (fun i => (f _).ys)
  refine ⟨⟨C.subseq (hp.comp hq), B, hb, fun i => f (φ (ψ i)), X, Y, dx, dy, ix, iy,
    locally_subseq tx hq, ty, ?_, ?_⟩⟩
  · exact tendsto_nhds_unique (tx.tendsto_at h0)
      (tendsto_const_nhds.congr (fun i => (f (φ i)).x0.symm))
  · have ha : P.clearance * (1/B) / 4 ≤ ‖Y 0‖ :=
      ge_of_tendsto (ty.tendsto_at h0).norm (Eventually.of_forall fun i => (f (φ (ψ i))).y0)
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) ha)

end Phases.Landing
end MandelbrotArea.Kurik.Rate
