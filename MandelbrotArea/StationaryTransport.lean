module

public import MandelbrotArea.PhysicalGrowth
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform Koebe estimates along a path

A single mesh on the parameter interval works for every lift described
by local univalent charts of a fixed radius. The chart used to travel
backwards can differ from the chart used to travel forwards.
-/

open Metric Set

namespace MandelbrotArea.Periods.Stationary

/-- After at most n steps, the factor controlling both directions of the
scale comparison also bounds the total distance from the starting point. -/
private lemma transport_mesh {X : Type*} [PseudoMetricSpace X]
    {x : ℝ → X} {D : ℝ → ℝ} {ε : ℝ} (p : 0 < ε) (d : 0 < D 0)
    (step : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist s t ≤ ε →
      D t ≤ 2 * D s ∧ dist (x t) (x s) ≤ D s)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (reach : t ≤ n * ε) :
    D 0 ≤ 2^n * D t ∧ D t ≤ 2^n * D 0 ∧ dist (x t) (x 0) ≤ 2^n * D 0 := by
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at reach
    rw [le_antisymm reach ht.1, pow_zero, one_mul, dist_self]
    exact ⟨le_rfl, le_rfl, d.le⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at reach
    let s := min t (n * ε)
    have st : s ≤ t := min_le_left _ _
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min ht.1 (by positivity), st.trans ht.2⟩
    have near : dist t s ≤ ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr st), sub_le_comm]
      exact le_min (sub_le_self _ p.le) (by linarith only [reach])
    obtain ⟨a,b,c⟩ := ih s hs (min_le_right _ _)
    obtain ⟨u,v⟩ := step s hs t ht (by rwa [dist_comm])
    have l := (step t ht s hs near).1
    refine ⟨a.trans ?_, u.trans ?_, (dist_triangle _ (x s) _).trans ?_⟩
    · rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left l (by positivity)
    · rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left b (by positivity)
    · rw [pow_succ', mul_assoc, two_mul]
      exact add_le_add (v.trans b) c

/-- A fixed continuous path and chart radius admit one constant for all
lifts. A chart must describe the lift up to each time reachable from its
center without leaving the chart disk. No regularity of the lift or of
its norm of derivative is assumed separately. -/
public theorem path_transport {γ : ℝ → ℂ} {δ : ℝ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : ℝ → ℂ) (D : ℝ → ℝ), 0 < D 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ g : ℂ → ℂ,
        AnalyticOnNhd ℂ g (ball (γ t) δ) ∧ InjOn g (ball (γ t) δ) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, (∀ v ∈ uIcc t u, γ v ∈ ball (γ t) δ) →
          x u = g (γ u) ∧ D u = ‖deriv g (γ u)‖) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        D 0 / C ≤ D t ∧ D t ≤ C * D 0 ∧ dist (x t) (x 0) ≤ C * D 0 := by
  obtain ⟨η,hη,small⟩ := uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ)
    (min (δ/8) (1/2)) (by positivity)
  have p := half_pos hη
  obtain ⟨n,hn⟩ := exists_nat_ge (1 / (η/2))
  refine ⟨2^n, one_le_pow₀ (by norm_num), ?_⟩
  intro x D d charts
  have step : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist s t ≤ η/2 →
      D t ≤ 2 * D s ∧ dist (x t) (x s) ≤ D s := by
    intro s hs t ht near
    obtain ⟨g,a,i,lift⟩ := charts s hs
    obtain ⟨xs,ds⟩ := lift s hs (by simp [hδ])
    have close : dist s t < η := near.trans_lt (half_lt_self hη)
    obtain ⟨xt,dt⟩ := lift t ht (by
      intro v hv
      have h := small s hs v (uIcc_subset_Icc hs ht hv)
        ((Real.dist_left_le_of_mem_uIcc hv).trans_lt close)
      rw [mem_ball, dist_comm]
      exact (lt_min_iff.mp h).1.trans (by linarith only [hδ]))
    obtain ⟨r,b⟩ := lt_min_iff.mp (small t ht s hs (by rwa [dist_comm]))
    obtain ⟨move,scale⟩ := Renorm.Visits.physical_growth a i
      (show 8 * dist (γ t) (γ s) < δ by linarith only [r])
    rw [xt,dt,xs,ds]
    exact ⟨scale, move.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [b]))⟩
  intro t ht
  obtain ⟨l,u,m⟩ := transport_mesh p d step n t ht (ht.2.trans ((div_le_iff₀ p).mp hn))
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]),u,m⟩

end MandelbrotArea.Periods.Stationary
