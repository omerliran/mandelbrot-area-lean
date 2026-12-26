module

public import MandelbrotArea.SolidDisk
public import MandelbrotArea.SquaringChart
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Nested disks in an interior chart

Two fixed chart radii enclose the given compact set. Their intermediate
radii can be chosen after the number of pullbacks has been determined.
All closure and frontier calculations take place inside the chart.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

variable {K Z : Set ℂ} {ψ : ℂ → ℂ} {r R : ℝ}

private lemma chart_closure (d : DiskMap ψ Z) (p : 0 < r) (u : r < 1) :
    closure (ψ '' ball 0 r) = ψ '' closedBall 0 r := by
  have b : closure (ball (0:ℂ) r) ⊆ disk :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball u)
  have k : IsCompact (closure (ball (0:ℂ) r)) := by
    rw [closure_ball _ p.ne']
    exact isCompact_closedBall _ _
  rw [← image_closure_of_isCompact k (d.analytic.continuousOn.mono b),closure_ball _ p.ne']

private lemma chart_frontier (d : DiskMap ψ Z) (p : 0 < r) (u : r < 1) :
    IsPreconnected (frontier (ψ '' ball 0 r)) := by
  have b : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball u
  have o := d.openImage _ isOpen_ball (ball_subset_ball u.le)
  rw [o.frontier_eq,chart_closure d p u,
    ← (d.bij.injOn.mono b).image_sdiff_subset ball_subset_closedBall,closedBall_sdiff_ball]
  exact (isPreconnected_sphere (by simp) _ _).image ψ
    (d.analytic.continuousOn.mono (sphere_subset_closedBall.trans b))

private lemma chart_disk (d : DiskMap ψ Z) (p : 0 < r) (u : r < 1) :
    ∃ φ, DiskMap φ (ψ '' ball 0 r) := by
  obtain ⟨f,b,_⟩ := round_chart (c:=0) p (by simpa using p)
  have i : ball (0:ℂ) r ⊆ disk := ball_subset_ball u.le
  exact ⟨ψ ∘ f,DiskMap.of_bij
    (fun _ h ↦ (d.analytic _ (i (b.bij.mapsTo h))).comp (b.analytic _ h))
    ((d.bij.injOn.mono i).bijOn_image.comp b.bij)⟩

private lemma radii (l : r < R) {n : ℕ} (p : 0 < n) :
    ∃ ρ : ℕ → ℝ, StrictMono ρ ∧ ρ 0 = r ∧ ρ n = R := by
  have q : 0 < (n:ℝ) := by exact_mod_cast p
  have t := div_pos (sub_pos.mpr l) q
  refine ⟨fun j ↦ r + j * ((R-r)/n),fun i j h ↦ ?_,by simp,?_⟩
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) t) r
  · simp [mul_div_cancel₀ _ q.ne']

/-- A compact subset of a chart admits two relatively compact open
neighborhoods with an arbitrarily long chain of nested disks between them.
The outer neighborhood has preconnected frontier. -/
public theorem subdisks (k : IsCompact K) (s : K ⊆ Z) (d : DiskMap ψ Z) :
    ∃ W₀ W : Set ℂ, K ⊆ W₀ ∧ (∃ φ, DiskMap φ W₀) ∧ closure W₀ ⊆ W ∧ IsOpen W ∧
      IsCompact (closure W) ∧ closure W ⊆ Z ∧ IsPreconnected (frontier W) ∧
      ∀ N : ℕ, 2 ≤ N → ∃ D : ℕ → Set ℂ, W₀ ⊆ D 0 ∧ D (N-1) = W ∧
        (∀ j, j+1 < N → closure (D j) ⊆ D (j+1)) ∧
        ∀ j < N, D j ⊆ W ∧ K ⊆ D j ∧ ∃ φ, DiskMap φ (D j) := by
  obtain ⟨r,p,l,m⟩ := Envelope.circle d k s
  obtain ⟨R,e,u⟩ := exists_between l
  have q := p.trans e
  have b : closedBall (0:ℂ) R ⊆ disk := closedBall_subset_ball u
  refine ⟨ψ '' ball 0 r,ψ '' ball 0 R,m,chart_disk d p l,
    ?_,d.openImage _ isOpen_ball (ball_subset_ball u.le),?_,?_,chart_frontier d q u,?_⟩
  · rw [chart_closure d p l]
    exact image_mono (closedBall_subset_ball e)
  · rw [chart_closure d q u]
    exact (isCompact_closedBall _ _).image_of_continuousOn (d.analytic.continuousOn.mono b)
  · rw [chart_closure d q u]
    exact image_subset_iff.mpr (fun _ v ↦ d.bij.mapsTo (b v))
  intro N h
  obtain ⟨ρ,t,a,c⟩ := radii e (n:=N-1) (by omega)
  have lower (j : ℕ) : r ≤ ρ j := a ▸ t.monotone (Nat.zero_le j)
  have upper {j : ℕ} (w : j < N) : ρ j ≤ R := c ▸ t.monotone (show j ≤ N-1 by omega)
  refine ⟨fun j ↦ ψ '' ball 0 (ρ j),by simp [a],by simp [c],?_,?_⟩
  · intro j w
    rw [chart_closure d (p.trans_le (lower j)) ((upper (by omega : j < N)).trans_lt u)]
    exact image_mono (closedBall_subset_ball (t (Nat.lt_succ_self j)))
  intro j w
  exact ⟨image_mono (ball_subset_ball (upper w)),m.trans (image_mono (ball_subset_ball (lower j))),
    chart_disk d (p.trans_le (lower j)) ((upper w).trans_lt u)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage
