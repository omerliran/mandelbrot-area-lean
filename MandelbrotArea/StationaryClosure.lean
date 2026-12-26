module

public import MandelbrotArea.StationaryPatch
public import MandelbrotArea.StationaryTracks
public import MandelbrotArea.StationaryAlternateMass
public import MandelbrotArea.StationaryPrincipalOverlap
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

/-!
# Forced closure and univalence on arbitrary disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ} {ρ σ L C : ℝ} {r₀ : ℕ → ℝ} {h l : ℕ} {η : ℝ}

namespace Sample

variable {ι : Type} {A : ι → Sample} {U : Ultrafilter ι}

/-- An alternate branch on any of the prescribed patches must be the
principal one. The constants are fixed before taking the limit. -/
public theorem close_lift
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (hc : 8 ≤ C) (hp : 0 < ρ) (hs : ρ ≤ 1)
    (hk : IsCompact K) (sub : K ⊆ ball (0:ℂ) (1/256)) (off : 0 ∉ K) :
    ∀ᶠ i in (U : Filter ι), ∀ {w : ℂ} {G : ℂ → ℂ}, ball w ρ ⊆ K →
      Inverse (A i).c (2*(A i).p) (A i).f G (ball w ρ) →
      Centered (A i).c (A i).z (A i).p (A i).h (2*(A i).p) (A i).r G w C →
      G w = (A i).g w := by
  obtain ⟨ε,ep,lower⟩ := alternate_mass hc hp hs
  obtain ⟨N,ov⟩ := crowding (show 1 ≤ C by linarith) hp hs
  have d := half_pos ep
  have t : Tendsto (fun i ↦ ((2:ℝ)+N) * ∫ x, loss (A i).Q x) (U : Filter ι) (𝓝 0) := by
    simpa only [mul_zero] using (loss_zero (A := A) mu).const_mul ((2:ℝ)+N)
  filter_upwards [patch_error (A := A) (U := U) mu hk sub off d,
    t.eventually (gt_mem_nhds d)] with i err loss_small w G near v cent
  let S := A i
  let W := closedBall w (ρ/16)
  have inner : W ⊆ ball w ρ := closedBall_subset_ball (by linarith only [hp])
  have inside := inner.trans near
  have avoid (x) (hx : x ∈ ball w ρ) : ∀ j < S.p, S.f x ≠ S.X j :=
    chart_avoids S.fr S.hh ((mem_ball_zero_iff.mp (sub (near hx))).trans (by norm_num))
      (fun e ↦ off (e ▸ near hx))
  have skip (x) (hx : x ∈ W) := avoid x (inner hx)
  have l := lower S.fr S.hh S.inv S.prof v cent skip
  have b := ov S.e S.fr S.hh le_rfl v avoid cent
  have a := principal_overlap S.e S.lo.le S.hi S.s S.fr S.hh S.u S.base (inside.trans sub)
  have u := S.u.mono isOpen_ball ((near.trans sub).trans (ball_subset_ball (by norm_num)))
  have small : ((2:ℝ)+N) * (∫ x, loss S.Q x) < ε/2 * S.M :=
    lt_of_lt_of_le loss_small (le_mul_of_one_le_right d.le S.prof.one)
  have eq := u.forced v S.inv (convex_ball _ _).isPreconnected (isCompact_closedBall _ _)
    inner skip a b (by
      rw [Nat.cast_ofNat]
      refine ((add_lt_add_of_le_of_lt (err W inside) small).trans_le ?_).trans_le l
      exact le_of_eq (by ring))
  exact (eq (mem_ball_self hp)).symm

/-- A small fixed annulus contains the moving disks used by every track. -/
private lemma ring_patch (pos : 0 < η) (small : η ≤ 1/65536) (rad : ρ ≤ η/256) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball 0 (1/256) ∧ 0 ∉ K ∧
      ∀ w : ℂ, η/4 ≤ ‖w‖ → ‖w‖ ≤ 32*η → ball w ρ ⊆ K := by
  refine ⟨closedBall 0 (64*η) \ ball 0 (η/8),
    (isCompact_closedBall _ _).diff isOpen_ball,
    sdiff_subset.trans (closedBall_subset_ball (by linarith)),
    fun h ↦ h.2 (mem_ball_self (by positivity)),?_⟩
  intro w a b x hx
  have l := mem_ball.mp hx
  refine ⟨mem_closedBall.mpr ((dist_triangle x w 0).trans (by
    rw [dist_zero_right]; linarith)),?_⟩
  intro h
  have g := dist_triangle w x 0
  rw [dist_comm w x,dist_zero_right] at g
  linarith only [mem_ball.mp h,l,g,a,rad,pos]

/-- For every prescribed radius the full return becomes univalent
in the chart at the smallest mark. -/
public theorem large_return
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1)) (big : 2 ≤ R) :
    ∀ᶠ i in (U : Filter ι), InjOn (A i).F
      (ball ((A i).X (A i).h) (R * (A i).r (A i).h / 16)) := by
  have pos : (0:ℝ) < 1/65536 := by norm_num
  obtain ⟨C,ρ,eight,rp,rs,alt⟩ := track_alternative big pos le_rfl
  obtain ⟨K,k,sub,off,n⟩ := ring_patch pos le_rfl rs
  filter_upwards [close_lift (A := A) (U := U) mu eight rp (by linarith) k sub off] with i eq
  let S := A i
  rcases alt S.e S.lo.le S.hi S.s S.fr S.hh S.u S.base with u|⟨w,G,a,b,v,d,g⟩
  · exact u
  · exact (d (eq (n w a b) v g)).elim

end Sample

end
end MandelbrotArea.Periods.Stationary
