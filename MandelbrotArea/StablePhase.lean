module

public import MandelbrotArea.TailChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Locally bounded orbits and compact little filled sets

In any region of locally bounded iterates, a compact filled set is
relatively open. A connected open disk in the region which meets
the filled set is therefore entirely inside it.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


/-- A neighborhood with a uniform bound on every iterate. -/
@[expose] public def StablePhase (c z : ℂ) :=
  ∃ R B : ℝ, 0 < R ∧ ∀ w ∈ ball z R, ∀ i : ℕ, ‖(quad c)^[i] w‖ ≤ B

public lemma StablePhase.uniform {c z : ℂ} (h : StablePhase c z) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ i : ℕ, dist ((quad c)^[i] w) ((quad c)^[i] z) < ε := by
  obtain ⟨R,B,p,b⟩ := h
  have t : Tendsto (fun w ↦ (B+B)/R * dist w z) (𝓝 z) (𝓝 0) := by
    simpa using (show ContinuousAt (fun w ↦ (B+B)/R * dist w z) z by fun_prop).tendsto
  filter_upwards [ball_mem_nhds z p,t.eventually (gt_mem_nhds e)] with w hw l
  intro i
  have d : DifferentiableOn ℂ ((quad c)^[i]) (ball z R) :=
    fun v _ ↦ (iterate_entire c i v (mem_univ _)).differentiableAt.differentiableWithinAt
  have m : MapsTo ((quad c)^[i]) (ball z R) (closedBall ((quad c)^[i] z) (B+B)) := by
    intro u hu
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (b u hu i) (b z (mem_ball_self p) i))
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball d m hw).trans_lt l

public lemma stable_interior {c : ℂ} {U : Set ℂ} {q : ℕ} (op : IsOpen U)
    (k : IsCompact (filled ((quad c)^[q]) U)) {x : ℂ} (s : StablePhase c x)
    (h : x ∈ filled ((quad c)^[q]) U) : x ∈ interior (filled ((quad c)^[q]) U) := by
  obtain ⟨ε,e,m⟩ := k.exists_thickening_subset_open op (fun y l ↦ l 0)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [s.uniform e] with w hw
  intro i
  have p : ((quad c)^[q])^[i] x ∈ filled ((quad c)^[q]) U := by
    intro j
    rw [← iterate_add_apply]
    exact h _
  exact m (mem_thickening_iff.mpr ⟨_,p,by rw [← iterate_mul]; exact hw _⟩)

public theorem stable_connected {c : ℂ} {U S : Set ℂ} {q : ℕ} (op : IsOpen U)
    (k : IsCompact (filled ((quad c)^[q]) U)) (d : IsPreconnected S)
    (s : ∀ x ∈ S, StablePhase c x) (m : (S ∩ filled ((quad c)^[q]) U).Nonempty) :
    S ⊆ filled ((quad c)^[q]) U := by
  let K := filled ((quad c)^[q]) U
  have b : S ⊆ interior K ∪ Kᶜ := by
    intro z hz
    by_cases a : z ∈ K
    · exact Or.inl (stable_interior op k (s z hz) a)
    exact Or.inr a
  obtain ⟨x,hx,e⟩ := m
  exact (d.subset_left_of_subset_union isOpen_interior k.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) b
    ⟨x,hx,stable_interior op k (s x hx) e⟩).trans interior_subset

end
end MandelbrotArea.Periods.Renorm
