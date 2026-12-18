module

public import MandelbrotArea.PhaseRadius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Trapping disks and uniform stable neighborhoods

Finite unions of forward images of a compact trapping set bound the
original orbit at every time, not just at multiples of the return time.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public theorem orbit_bound {c : ℂ} {q : ℕ} (p : 0 < q) {K : Set ℂ} (k : IsCompact K) :
    ∃ B : ℝ, ∀ z : ℂ, (∀ i : ℕ, ((quad c)^[q])^[i] z ∈ K) →
      ∀ n : ℕ, ‖(quad c)^[n] z‖ ≤ B := by
  let S (i : Fin q) := (quad c)^[i.val] '' K
  have a : IsCompact (⋃ i : Fin q, S i) := by
    apply isCompact_iUnion
    intro i
    exact k.image (continuous_iff_continuousAt.mpr fun z ↦
      (iterate_entire c i.val z (mem_univ _)).continuousAt)
  obtain ⟨B,b⟩ := a.isBounded.exists_norm_le
  refine ⟨B,fun z h n ↦ b _ ?_⟩
  refine mem_iUnion.mpr ⟨⟨n%q,Nat.mod_lt _ p⟩,_,h (n/q),?_⟩
  change (quad c)^[n%q] (((quad c)^[q])^[n/q] z) = _
  rw [← iterate_mul,← iterate_add_apply,Nat.mod_add_div]

public lemma stable_open (c : ℂ) : IsOpen {z | StablePhase c z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨R,B,p,h⟩
  filter_upwards [ball_mem_nhds x p] with z hz
  obtain ⟨r,b,d⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  exact ⟨r,B,b,fun y l ↦ h y (d l)⟩

public lemma StablePhase.forward {c z : ℂ} (s : StablePhase c z) (i : ℕ) :
    StablePhase c ((quad c)^[i] z) := by
  obtain ⟨R,B,p,h⟩ := s
  obtain ⟨r,b,d⟩ := Metric.mem_nhds_iff.mp ((iterate_open c i).image_mem_nhds
    (ball_mem_nhds z p))
  refine ⟨r,B,b,fun w hw j ↦ ?_⟩
  obtain ⟨x,k,rfl⟩ := d hw
  rw [← iterate_add_apply]
  exact h x k _

variable {c p : ℂ} {m : ℕ} (h : Attracts c p m)
include h

public theorem trap :
    ∃ (R b : ℝ), 0 < R ∧ 0 < b ∧ b < 1 ∧
      MapsTo ((quad c)^[m]) (closedBall p R) (closedBall p R) ∧
      ∀ z ∈ closedBall p R, ‖deriv ((quad c)^[m]) z‖ ≤ b := by
  obtain ⟨μ,d,u⟩ := h.derivative
  obtain ⟨b,l,j⟩ := exists_between u
  have a := (iterate_entire c m p (mem_univ _)).deriv.continuousAt.norm
  have t : ∀ᶠ z in 𝓝 p, ‖deriv ((quad c)^[m]) z‖ < b :=
    a.eventually (gt_mem_nhds (by dsimp; rwa [d.deriv]))
  obtain ⟨R,r,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp t
  refine ⟨R,b,r,(norm_nonneg μ).trans_lt l,j,?_,fun z hz ↦ (k hz).le⟩
  intro z hz
  have w := (convex_closedBall p R).norm_image_sub_le_of_norm_deriv_le
    (f := (quad c)^[m]) (fun y _ ↦ (iterate_entire c m y (mem_univ _)).differentiableAt)
    (fun y hy ↦ (k hy).le) (mem_closedBall_self r.le) hz
  rw [h.fix,← dist_eq_norm,← dist_eq_norm] at w
  exact w.trans ((mul_le_of_le_one_left dist_nonneg j.le).trans (mem_closedBall.mp hz))

public theorem attracts_stable : StablePhase c p := by
  obtain ⟨R,_,r,_,_,t,_⟩ := trap h
  obtain ⟨B,b⟩ := orbit_bound (c := c) h.pos (isCompact_closedBall p R)
  exact ⟨R,B,r,fun z hz ↦ b z fun i ↦ t.iterate i (ball_subset_closedBall hz)⟩

public theorem uniform_stable :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ z ∈ ball (critical n c) R, StablePhase c z := by
  let S := Set.range (fun i : Fin m ↦ (quad c)^[i.val] p)
  have k : IsCompact S := (finite_range _).isCompact
  have sub : S ⊆ {z | StablePhase c z} := by
    rintro _ ⟨i,rfl⟩
    exact (attracts_stable h).forward _
  obtain ⟨R,r,g⟩ := k.exists_thickening_subset_open (stable_open c) sub
  have t := h.captured (isOpen_thickening (δ := R/2) (E := S)) (fun i l ↦
    mem_thickening_iff.mpr ⟨_,⟨⟨i,l⟩,rfl⟩,by rw [dist_self]; positivity⟩)
  refine ⟨R/2,by positivity,?_⟩
  filter_upwards [t] with n hn
  obtain ⟨y,hy,s⟩ := mem_thickening_iff.mp hn
  intro z hz
  rw [critical_eq,mem_ball] at hz
  exact g (mem_thickening_iff.mpr ⟨y,hy,(dist_triangle z _ y).trans_lt (by linarith)⟩)

end
end MandelbrotArea.Periods.Renorm
