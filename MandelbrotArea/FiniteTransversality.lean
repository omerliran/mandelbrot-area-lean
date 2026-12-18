module

public import MandelbrotArea.SummableTransversality
public import MandelbrotArea.ComponentMass
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Ray.Multibrot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform transversality for long finite orbit segments

A single summable majorant for the inverse derivatives on a family
of finite initial segments prevents cancellation of the complex sum,
uniformly over all sufficiently long segments. No summability is
assumed beyond the end of a segment.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {A : ℕ → ℝ} {N : ℕ → ℕ}

@[expose] public def Dominated (A : ℕ → ℝ) (c : ℂ) (n : ℕ) :=
  ∀ i < n, ‖(dyn c i)⁻¹‖ ≤ A i

public lemma compact_exceptional : IsCompact exceptional := by
  have h : IsCompact M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  exact h.inter_right attracting_open.isClosed_compl

public lemma live (h : c ∈ exceptional) (n : ℕ) : dyn c n ≠ 0 := by
  induction n with
  | zero => simp [dyn,orbit]
  | succ n ih =>
    rw [dyn_succ]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (fun v ↦ h.2 (centers_subset ⟨n,v⟩))) ih

public lemma converges (h : c ∈ exceptional) (u : Tendsto x atTop (𝓝 c))
    (g : Tendsto N atTop atTop) (s : Summable A) (p : ∀ i, 0 ≤ A i)
    (a : ∀ j, Dominated A (x j) (N j)) :
    Tendsto (fun j ↦ ∑ i ∈ Finset.range (N j), (dyn (x j) i)⁻¹) atTop (𝓝 (∑' i, (dyn c i)⁻¹)) ∧
    (∑' i, (dyn c i)⁻¹) ≠ 0 := by
  let f : ℕ → ℕ → ℂ := fun j i ↦ if i < N j then (dyn (x j) i)⁻¹ else 0
  have e (j) : (∑' i, f j i) = ∑ i ∈ Finset.range (N j), (dyn (x j) i)⁻¹ := by
    rw [tsum_eq_sum (s := Finset.range (N j))]
    · exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr (fun l ↦ (l (Finset.mem_range.mp hi)).elim)
    · exact fun i hi ↦ ite_eq_right (fun l ↦ hi (Finset.mem_range.mpr l))
  have v (i) : Tendsto (fun j ↦ f j i) atTop (𝓝 (dyn c i)⁻¹) := by
    have t : Tendsto (fun j ↦ dyn (x j) i) atTop (𝓝 (dyn c i)) :=
      ((continuous_orbit i).snd.tendsto (c,c)).comp (u.prodMk_nhds u)
    apply (t.inv₀ (live h i)).congr'
    filter_upwards [g.eventually (eventually_gt_atTop i)] with j hj
    simp only [f,ite_eq_left hj]
  have k (j i) : ‖f j i‖ ≤ A i := by
    unfold f
    split
    · exact a j _ ‹_›
    · rw [norm_zero]; exact p i
  have t := tendsto_tsum_of_dominated_convergence s v (Eventually.of_forall k)
  simp only [e] at t
  exact ⟨t,nonvanish c h.1 (live h) (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ le_of_tendsto (v i).norm (Eventually.of_forall fun j ↦ k j i)) s)⟩

public theorem uniform (s : Summable A) (p : ∀ i, 0 ≤ A i) :
    ∃ d : ℝ, 0 < d ∧ ∃ N, ∀ c ∈ exceptional, ∀ n ≥ N, Dominated A c n →
      d ≤ ‖∑ i ∈ Finset.range n, (dyn c i)⁻¹‖ := by
  by_contra! t
  choose x h N l a v using fun j : ℕ ↦
    t (1/((j:ℝ)+1)) (by positivity) j
  obtain ⟨c,hc,φ,m,u⟩ := compact_exceptional.tendsto_subseq h
  have g : Tendsto N atTop atTop := tendsto_atTop_mono l tendsto_id
  obtain ⟨b,w⟩ := converges hc u (g.comp m.tendsto_atTop) s p (fun j ↦ a (φ j))
  have y : Tendsto (fun j : ℕ ↦ 1/((φ j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp m.tendsto_atTop
  exact (norm_pos_iff.mpr w).not_ge
    (le_of_tendsto_of_tendsto' b.norm y (fun j ↦ (v (φ j)).le))

end
end MandelbrotArea.Periods.SummableOrbit
