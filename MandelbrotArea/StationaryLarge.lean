module

public import MandelbrotArea.StationaryAccess
import MandelbrotArea.StationaryIdentity
import MandelbrotArea.PhysicalGrowth
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Injectivity on a large disk after a closed continuation

The continued branch need only meet the principal inverse at the
chosen access point. Agreement on a small common disk identifies its
value at the origin. The frame ratio and Koebe quarter then give a
disk of injectivity for a full forward return.
-/

open Set Function Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z w : ℂ} {p m h j k : ℕ} {r : ℕ → ℝ} {g G : ℂ → ℂ} {R : ℝ}

private lemma prefix_inj {f : ℂ → ℂ} {V : Set ℂ} (u : Inverse c m f G V) (l : p ≤ m) :
    InjOn ((quad c)^[p]) (G '' V) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
  have b := congrArg ((quad c)^[m-p]) eq
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel l] at b
  exact congrArg G (u.inj hx hy ((u.endpt x hx).symm.trans (b.trans (u.endpt y hy))))

private lemma large_center (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (high : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hh : h < p) (hk : k < p)
    (lower : p ≤ m) (upper : m ≤ 2*p) (dest : (h+m)%p = k) (pos : 0 < R)
    (H : Inverse c m (chart (point c z k) (r k)) G (ball 0 R))
    (center : G 0 = point c z h) :
    InjOn ((quad c)^[p]) (ball (point c z h) (R * r h / 16)) := by
  have rp := (fr k hk).1
  have d := congrArg norm (H.mul_deriv (j := m) le_rfl (mem_ball_self pos))
  rw [node_last,center,(chart_deriv _ _ _).deriv,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg rp.le] at d
  have n := pos_of_mul_pos_left (rp.trans_eq d.symm) (norm_nonneg _)
  have bound := (ratios e (Nat.zero_lt_of_lt hh) lo s fr hh upper).2
  rw [dest] at bound
  have slope : r h / 4 ≤ ‖deriv G 0‖ := by
    apply (mul_le_mul_iff_right₀ n).mp
    rw [← mul_div_assoc,d,div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm (r k)]
    exact bound.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) high 2).trans_eq (by norm_num)) rp.le)
  have i := H.injective (j := m) le_rfl
  rw [node_last] at i
  have cover := koebe_quarter' H.ana i
  rw [center] at cover
  refine (prefix_inj H lower).mono ((ball_subset_ball ?_).trans cover)
  linarith only [mul_le_mul_of_nonneg_left slope pos.le]

/-- A large inverse agreeing with the principal branch at the access point
forces injectivity of the full return near the original mark. -/
public theorem large (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (high : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hh : h < p)
    (u : Inverse c (2*p) (chart (point c z h) (r h)) g (ball 0 (1/16)))
    (base : g 0 = point c z h) (hk : k < p) (hj : j ≤ p) (lab : label p h j = k)
    (big : 2 ≤ R) (small : ‖w‖ ≤ 1/1024)
    (H : Inverse c (2*p-j) (chart (point c z k) (r k)) G (ball 0 R))
    (H_at : G (access c z p k j r g w) = g w) :
    InjOn ((quad c)^[p]) (ball (point c z h) (R * r h / 16)) := by
  obtain ⟨a,i,fix,_,b⟩ := access_properties e lo high s fr hh u base hk hj lab
  let B := ball (0:ℂ) (1/256)
  have sub : B ⊆ ball 0 (1/16) := ball_subset_ball (by norm_num)
  have maps : MapsTo (access c z p k j r g) B (ball 0 R) := by
    intro v hv
    have t := mem_ball.mp hv
    have near := (Renorm.Visits.physical_growth a i
      (show 8 * dist v 0 < 1/16 by linarith only [t])).1
    rw [fix] at near
    exact mem_ball.mpr (near.trans_lt (by
      linarith only [big,t,mul_le_of_le_one_right
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (dist_nonneg (x := v) (y := 0))) b]))
  have v : Inverse c (2*p-j) (node c (2*p) g j) g B :=
    ⟨isOpen_ball,(u.injective (show j ≤ 2*p by omega)).mono sub,
      u.ana.mono sub,fun _ _ ↦ rfl⟩
  have l : Inverse c (2*p-j) (node c (2*p) g j) (G ∘ access c z p k j r g) B := by
    refine ⟨v.op,v.inj,H.ana.comp (a.mono sub) maps,fun t ht ↦ ?_⟩
    rw [comp_apply,H.endpt _ (maps ht),access,comp_apply,chart_coord _ _ (fr k hk).1]
  have hw : w ∈ B := mem_ball_zero_iff.mpr (by linarith only [small])
  have same := l.agree v (convex_ball _ _).isPreconnected hw H_at
  have center := same (mem_ball_self (by norm_num : (0:ℝ) < 1/256))
  rw [comp_apply,fix,base] at center
  refine large_center e lo high s fr hh hk (by omega) (by omega) ?_ (by linarith) H center
  rwa [← Nat.add_sub_assoc (by omega : j ≤ 2*p)]

end
end MandelbrotArea.Periods.Stationary
