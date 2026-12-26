module

public import MandelbrotArea.StationaryMarks
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Compactness.Lindelof

/-!
# The regular set of the limiting differential

The limiting marks are discrete, and the zeros off them form another
discrete set by analytic uniqueness. Both sets are countable. Their
union may accumulate at the limiting marks, but its complement is
open, connected and dense and contains arbitrarily large circles.
-/

open Set Filter Metric

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q : ℂ → ℂ}

public theorem E_countable (A : ι → Focus) (U : Ultrafilter ι) : (E A U).Countable :=
  IsLindelof.of_coe.countable_of_isDiscrete (E_discrete A U)

public theorem E_connected (A : ι → Focus) (U : Ultrafilter ι) : IsPreconnected (E A U)ᶜ :=
  ((E_countable A U).isConnected_compl_of_one_lt_rank (by simp)).2

public theorem regular_open (an : AnalyticOnNhd ℂ q (E A U)ᶜ) :
    IsOpen {z : ℂ | z ∉ E A U ∧ q z ≠ 0} :=
  an.continuousOn.isOpen_inter_preimage (E_closed A U).isOpen_compl
    (isClosed_singleton (x := (0:ℂ))).isOpen_compl

public theorem regular_countable (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖) :
    ({z : ℂ | z ∉ E A U ∧ q z ≠ 0}ᶜ).Countable := by
  obtain ⟨x,m,p⟩ := peak
  have c : {z | q z = 0}ᶜ ∈ codiscreteWithin (E A U)ᶜ := by
    refine (an.eqOn_zero_or_eventually_ne_zero_of_preconnected (E_connected A U)).resolve_left ?_
    intro eq
    exact (norm_pos_iff.mp (zero_lt_one.trans_le p)) (eq m)
  have k := IsLindelof.of_coe.countable_of_isDiscrete (isDiscrete_of_codiscreteWithin c)
  apply ((E_countable A U).union k).mono
  intro z h
  by_cases hz : z ∈ E A U
  · exact Or.inl hz
  · exact Or.inr ⟨not_not.mp fun ne ↦ h ⟨hz, ne⟩, hz⟩

public theorem regular_connected (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖) :
    IsPreconnected {z : ℂ | z ∉ E A U ∧ q z ≠ 0} := by
  simpa only [compl_compl] using
    ((regular_countable an peak).isConnected_compl_of_one_lt_rank (by simp)).2

public theorem regular_dense (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖) :
    Dense {z : ℂ | z ∉ E A U ∧ q z ≠ 0} := by
  simpa only [compl_compl] using (regular_countable an peak).dense_compl ℝ

/-- Choose a large radius outside the countable image of the exceptional set. -/
public theorem regular_circle (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧ sphere (0:ℂ) r ⊆ {z : ℂ | z ∉ E A U ∧ q z ≠ 0} := by
  have d := ((regular_countable an peak).image (fun z ↦ dist z 0)).dense_compl ℝ
  obtain ⟨r,hr,lt⟩ := d.exists_gt (max R 0)
  refine ⟨r, (le_max_left _ _).trans_lt lt, (le_max_right _ _).trans_lt lt, ?_⟩
  intro z hz
  by_contra ne
  exact hr ⟨z, ne, mem_sphere.mp hz⟩

end MandelbrotArea.Periods.Stationary.Focus
