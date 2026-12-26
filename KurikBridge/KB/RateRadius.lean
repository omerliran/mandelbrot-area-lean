module

public import KB.RateDecay
public import Mathlib.Analysis.Complex.Schwarz

/-!
# The first unit-quarter variation of an orbit secant

A closed union of finitely many threshold sets gives an attained
radius and a pair witnessing the threshold. The same pair estimates
on larger disks can then be sharpened by Schwarz.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter
open scoped Classical Topology

namespace MandelbrotArea.Kurik.Rate

def ratio (c : ℂ) (i j : ℕ) (u : ℂ) := (x u i - x u j) / (x c i - x c j)

def threshold (c : ℂ) (N : ℕ) : Set ℂ :=
  ⋃ j ∈ Iic N, ⋃ i ∈ Iio j, {u : ℂ | (1 : ℝ)/4 ≤ ‖ratio c i j u - 1‖}

def radius (c : ℂ) (N : ℕ) := infDist c (threshold c N)

variable {c u : ℂ} {N i j : ℕ} {r : ℝ}

theorem diff_ratio (c : ℂ) (i j : ℕ) : Differentiable ℂ (ratio c i j) :=
  ((diff_x i).sub (diff_x j)).div_const _

theorem ratio_self (hinj : Injective (x c)) (hij : i < j) : ratio c i j c = 1 :=
  div_self (sub_ne_zero.mpr (hinj.ne hij.ne))

theorem threshold_closed (c : ℂ) (N : ℕ) : IsClosed (threshold c N) :=
  (finite_Iic N).isClosed_biUnion fun j _ =>
    (finite_Iio j).isClosed_biUnion fun i _ => isClosed_le continuous_const
      (((diff_ratio c i j).continuous.sub continuous_const).norm)

theorem threshold_nonempty (c : ℂ) (h : 0 < N) : (threshold c N).Nonempty := by
  refine ⟨0, mem_iUnion₂.mpr ⟨1, h, mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, ?_⟩⟩⟩
  change (1 : ℝ)/4 ≤ ‖ratio c 0 1 0 - 1‖
  norm_num [ratio]

theorem mem_threshold : u ∈ threshold c N ↔
    ∃ j ≤ N, ∃ i < j, (1 : ℝ)/4 ≤ ‖ratio c i j u - 1‖ := by
  simp [threshold]

theorem radius_pos (hinj : Injective (x c)) (h : 0 < N) : 0 < radius c N := by
  obtain ⟨z, hz, hd⟩ := (threshold_closed c N).exists_infDist_eq_dist (threshold_nonempty c h) c
  rw [radius, hd, dist_pos]
  rintro rfl
  obtain ⟨j, _, i, hij, hi⟩ := mem_threshold.mp hz
  rw [ratio_self hinj hij, sub_self, norm_zero] at hi
  norm_num at hi

theorem within_radius (hij : i < j) (hj : j ≤ N) (hu : u ∈ ball c (radius c N)) :
    ‖ratio c i j u - 1‖ < (1 : ℝ)/4 := by
  by_contra! h
  have hm : u ∈ threshold c N := mem_threshold.mpr ⟨j, hj, i, hij, h⟩
  exact (mem_ball.mp hu).not_ge (by rw [dist_comm]; exact infDist_le_dist_of_mem hm)

theorem pairScale_radius (hinj : Injective (x c)) (h : 0 < N) :
    pairScale c N (radius c N) := by
  intro i j hij hj u hu
  let S := {z : ℂ | ‖ratio c i j z - 1‖ ≤ (1 : ℝ)/4}
  have hs : IsClosed S := isClosed_le
    ((diff_ratio c i j).continuous.sub continuous_const).norm continuous_const
  have hs' : ball c (radius c N) ⊆ S := fun _ hz => (within_radius hij hj hz).le
  have he := closure_minimal hs' hs
  rw [closure_ball c (radius_pos hinj h).ne'] at he
  exact he hu

theorem radius_active (hinj : Injective (x c)) (h : 0 < N) :
    ∃ u ∈ sphere c (radius c N), ∃ j ≤ N, ∃ i < j,
      ‖ratio c i j u - 1‖ = (1 : ℝ)/4 := by
  obtain ⟨z, hz, hd⟩ := (threshold_closed c N).exists_infDist_eq_dist (threshold_nonempty c h) c
  have hb : z ∈ sphere c (radius c N) := by rw [mem_sphere, radius, hd, dist_comm]
  obtain ⟨j, hj, i, hij, hi⟩ := mem_threshold.mp hz
  exact ⟨z, hb, j, hj, i, hij,
    le_antisymm (pairScale_radius hinj h i j hij hj z (sphere_subset_closedBall hb)) hi⟩


theorem pairScale.ratio_bound (h : pairScale c N r) (hinj : Injective (x c))
    (hij : i < j) (hj : j ≤ N) (hu : u ∈ closedBall c r) :
    ‖ratio c i j u - 1‖ ≤ ((1 : ℝ)/4)/r * dist u c := by
  have hu' := mem_closedBall.mp hu
  rcases hu'.eq_or_lt with he | hs
  · have h0 : 0 ≤ r := dist_nonneg.trans hu'
    rcases h0.eq_or_lt with rfl | hr
    · have eu := dist_eq_zero.mp he
      simp [eu, ratio_self hinj hij]
    · rw [he, div_mul_cancel₀ _ hr.ne']
      exact h i j hij hj u hu
  have hm : MapsTo (ratio c i j) (ball c r) (closedBall (ratio c i j c) (1/4)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, ratio_self hinj hij]
    exact h i j hij hj z (ball_subset_closedBall hz)
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (diff_ratio c i j).differentiableOn hm (mem_ball.mpr hs)
  rwa [dist_eq_norm, ratio_self hinj hij] at he

namespace Phases

variable (P : Phases c)

def ρ (n : ℕ) := radius c (P.p n)

theorem positive_period (n : ℕ) : 0 < P.p n :=
  lt_of_lt_of_le (show 0 < P.p 0 by rw [P.start]; decide)
    ((strictMono_nat_of_lt_succ P.lt).monotone (Nat.zero_le n))

theorem ρ_pos (n : ℕ) : 0 < P.ρ n := radius_pos P.injective (P.positive_period n)

theorem ρ_scale (n : ℕ) : pairScale c (P.p n) (P.ρ n) :=
  pairScale_radius P.injective (P.positive_period n)

theorem ρ_active (n : ℕ) : ∃ u ∈ sphere c (P.ρ n), ∃ j ≤ P.p n, ∃ i < j,
    ‖ratio c i j u - 1‖ = (1 : ℝ)/4 :=
  radius_active P.injective (P.positive_period n)

def Record (γ : ℝ) (n : ℕ) : Prop := ∀ l ≤ n, γ^n * P.ρ n ≤ γ^l * P.ρ l

theorem late_records {d : ℕ} {κ : ℝ} (h : P.BlockLoss d κ) (hκ : 0 ≤ κ) (hk : κ < 1) :
    ∃ γ : ℝ, 1 < γ ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ n, N < n ∧ P.Record γ n ∧ γ ^ n * P.ρ n < ε := by
  obtain ⟨γ, hγ, ht⟩ := P.weighted_decay h hκ hk P.ρ P.ρ_scale P.ρ_pos
  refine ⟨γ, hγ, fun N ε hε => ?_⟩
  let F := fun n : ℕ => γ ^ n * P.ρ n
  have hp (n : ℕ) : 0 < F n := mul_pos (pow_pos (zero_lt_one.trans hγ) n) (P.ρ_pos n)
  have hn (n : ℕ) : (Finset.Iic n).Nonempty := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  obtain ⟨k, _, hmin⟩ := Finset.exists_min_image (Finset.Iic N) F (hn N)
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (lt_min hε (hp k)))).exists
  let m := 3+j*d
  change F m < min ε (F k) at hj
  obtain ⟨n, hnm, hbest⟩ := Finset.exists_min_image (Finset.Iic m) F (hn m)
  have ha := (hbest m (Finset.mem_Iic.mpr le_rfl)).trans_lt hj
  refine ⟨n, ?_, fun l hl => hbest l (Finset.mem_Iic.mpr
    (hl.trans (Finset.mem_Iic.mp hnm))), ha.trans_le (min_le_left _ _)⟩
  exact lt_of_not_ge (fun hn' => (ha.trans_le (min_le_right _ _)).not_ge
    (hmin n (Finset.mem_Iic.mpr hn')))

end Phases
end MandelbrotArea.Kurik.Rate
