module

public import MandelbrotArea.StationaryFocus
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum

/-!
# Limiting marks and compact avoidance

Use one ultrafilter for the changing finite configurations. Separation
persists in the limit. On any compact set disjoint from all limiting
marks, the moving marks eventually have a common positive clearance.
-/

open Set Filter Function Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type}

/-- Limits of moving marks along the given ultrafilter. -/
@[expose] public def E (A : ι → Focus) (U : Ultrafilter ι) : Set ℂ :=
  {x | ∃ b : ι → ℂ, (∀ᶠ i in (U : Filter ι), b i ∈ (A i).Z) ∧
    Tendsto b (U : Filter ι) (𝓝 x)}

variable {A : ι → Focus} {U : Ultrafilter ι} {x y : ℂ} {K : Set ℂ}

public lemma zero_mem_Z (S : Focus) : (0:ℂ) ∈ S.Z := ⟨S.h,S.hh,S.B_zero⟩

public lemma one_mem_Z (S : Focus) : (1:ℂ) ∈ S.Z := ⟨S.j,S.hj,S.B_one⟩

public lemma zero_mem_E (A : ι → Focus) (U : Ultrafilter ι) : (0:ℂ) ∈ E A U :=
  ⟨fun _ ↦ 0,Eventually.of_forall fun i ↦ (A i).zero_mem_Z,tendsto_const_nhds⟩

public lemma one_mem_E (A : ι → Focus) (U : Ultrafilter ι) : (1:ℂ) ∈ E A U :=
  ⟨fun _ ↦ 1,Eventually.of_forall fun i ↦ (A i).one_mem_Z,tendsto_const_nhds⟩

public lemma E_unit (m : x ∈ E A U) (ne : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨b,h,t⟩ := m
  exact ge_of_tendsto t.norm ((h.and (t.eventually_ne ne)).mono
    fun i u ↦ (A i).unit u.1 u.2)

public lemma Z_separated (S : Focus) (m : x ∈ S.Z) (n : y ∈ S.Z) (ne : x ≠ y) :
    1/16 ≤ dist x y := by
  obtain ⟨j,hj,rfl⟩ := m
  obtain ⟨k,hk,rfl⟩ := n
  exact S.separated hj hk (fun h ↦ ne (congrArg S.B h))

/-- Distinct limits have eventually distinct representatives. -/
public theorem E_separated (m : x ∈ E A U) (n : y ∈ E A U) (ne : x ≠ y) :
    1/16 ≤ dist x y := by
  obtain ⟨b,h,t⟩ := m
  obtain ⟨c,k,u⟩ := n
  apply ge_of_tendsto (t.dist u)
  filter_upwards [h,k,(t.dist u).eventually_ne (dist_ne_zero.mpr ne)] with i v w d
  exact (A i).Z_separated v w (dist_ne_zero.mp d)

private lemma closed_subset {L : Set ℂ} (m : L ⊆ E A U) : IsClosed L :=
  Metric.isClosed_of_pairwise_le_dist (by norm_num : (0:ℝ) < 1/16)
    fun _ h _ k ↦ E_separated (m h) (m k)

public theorem E_closed (A : ι → Focus) (U : Ultrafilter ι) : IsClosed (E A U) :=
  closed_subset Subset.rfl

public theorem E_discrete (A : ι → Focus) (U : Ultrafilter ι) : IsDiscrete (E A U) :=
  isDiscrete_iff_forall_mem_exists_isClosed.mpr fun L h ↦
    ⟨L,closed_subset h,inter_eq_self_of_subset_left h⟩

public theorem E_finite (hk : IsCompact K) : (K ∩ E A U).Finite :=
  Metric.finite_isBounded_inter_isClosed (E_discrete A U) hk.isBounded (E_closed A U)

/-- If no clearance works, closest pairs in the compact set and the moving
configuration have distance tending to zero. Compactness supplies a limit
of the first entries, which must therefore also be a limiting mark. -/
public theorem E_clear (hk : IsCompact K) (sub : K ⊆ (E A U)ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in (U : Filter ι), ∀ x ∈ K, ∀ y ∈ (A i).Z, δ ≤ dist x y := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ h ↦ h.elim⟩
  have closest (i : ι) :
      ∃ v ∈ K ×ˢ (A i).Z, IsMinOn (fun u : ℂ × ℂ ↦ dist u.1 u.2) (K ×ˢ (A i).Z) v := by
    have z : IsCompact (A i).Z := ((finite_Iio _).image (A i).B).isCompact
    exact (hk.prod z).exists_isMinOn (ne.prod ⟨0,(A i).zero_mem_Z⟩)
      (continuous_fst.dist continuous_snd).continuousOn
  choose v m d using closest
  have M : K ∈ U.map (fun i ↦ (v i).1) :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun i ↦ (m i).1)
  obtain ⟨x,hx,t⟩ := hk.ultrafilter_le_nhds' _ M
  have tx : Tendsto (fun i ↦ (v i).1) (U : Filter ι) (𝓝 x) := t
  by_contra no
  refine sub hx ⟨fun i ↦ (v i).2,Eventually.of_forall fun i ↦ (m i).2,tx.congr_dist ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have l : ¬ ∀ᶠ i in (U : Filter ι), ε ≤ dist (v i).1 (v i).2 := by
    intro ev
    refine no ⟨ε,he,?_⟩
    filter_upwards [ev] with i hi z hz w hw
    exact hi.trans (d i (show (z,w) ∈ K ×ˢ (A i).Z from ⟨hz,hw⟩))
  filter_upwards [Ultrafilter.eventually_not.mpr l] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact lt_of_not_ge hi

end MandelbrotArea.Periods.Stationary.Focus
