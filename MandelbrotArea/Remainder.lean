module

public import MandelbrotArea.AllPeriods
import Ray.Multibrot.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the endpoint directly

At each finite depth the set below is described by polynomial conditions.
Its intersection is exactly the set of bounded parameters without any
attracting cycle. Its area is retained in the limit, even if it is positive.
-/

open Metric Set Filter MeasureTheory
open scoped Real Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- Start at the critical value c. Neither escape nor an attracting
cycle has been certified up to and including step n. -/
@[expose] public def pending (n : ℕ) : Set ℂ :=
  ⋂ j : ℕ, ⋂ _ : j ≤ n, {c : ℂ | ‖(orbit c c j).1‖ ≤ 2} \ test j

public theorem mem_pending {c : ℂ} {n : ℕ} :
    c ∈ pending n ↔ ∀ j ≤ n, ‖(quad c)^[j] c‖ ≤ 2 ∧ c ∉ test j := by
  simp only [pending, mem_iInter, Set.mem_sdiff, mem_ofPred, (state _ _ _).1]

public lemma measurable_pending (n : ℕ) : MeasurableSet (pending n) := by
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  have h : Continuous (fun c : ℂ ↦ (orbit c c j).1) :=
    (continuous_orbit j).fst.comp (continuous_id.prodMk continuous_id)
  exact (isClosed_le h.norm continuous_const).measurableSet.inter (measurable_test j).compl

public theorem decreasing : Antitone pending := by
  intro i j hij c hc
  exact mem_pending.mpr fun k hk ↦ mem_pending.mp hc k (hk.trans hij)

public lemma pending_finite (n : ℕ) : volume (pending n) ≠ ⊤ := by
  have sub : pending n ⊆ closedBall (0 : ℂ) 2 := by
    intro c hc
    rw [mem_closedBall, dist_zero_right]
    exact (mem_pending.mp hc 0 (Nat.zero_le n)).1
  exact measure_ne_top_of_subset sub measure_closedBall_lt_top.ne

public theorem pending_inter : (⋂ n, pending n) = exceptional := by
  ext c
  constructor
  · intro h
    have e (n : ℕ) := mem_pending.mp (mem_iInter.mp h n) n le_rfl
    refine ⟨⟨2, ?_⟩, ?_⟩
    · intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [Function.iterate_succ_apply]
        simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
        exact (e n).1
    · intro hct
      obtain ⟨n, hn⟩ := mem_iUnion.mp hct
      exact (e n).2 hn
  · rintro ⟨hc, ht⟩
    rw [M_eq_multibrot] at hc
    refine mem_iInter.mpr fun n ↦ mem_pending.mpr fun j _ ↦ ⟨?_, ?_⟩
    · exact le_of_not_gt fun h ↦ not_multibrot_of_two_lt h hc
    · exact fun h ↦ ht (mem_iUnion.mpr ⟨j, h⟩)

/-- The whole exceptional area can be recovered from finite tests. -/
public theorem pending_limit :
    Tendsto (fun n ↦ volume.real (pending n)) atTop (𝓝 (volume.real exceptional)) := by
  have h := tendsto_measure_iInter_atTop (μ := volume)
    (fun i ↦ (measurable_pending i).nullMeasurableSet) decreasing ⟨0, pending_finite 0⟩
  rw [pending_inter] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top_of_subset sdiff_subset
    Interior.finite_M)).comp h

/-- A direct test for an arbitrary proposed closed value K. The right
hand side contains neither the exterior coefficients nor M. -/
public theorem candidate_iff (K : ℝ) :
    F 1 = K ↔
      Tendsto (fun n ↦ volume.real (pending n)) atTop
        (𝓝 (π * (9/16 - K) - (∫ a in Three.domain, ‖2*a+1‖^2) -
          ∑' n, volume.real (layer (n+4)))) := by
  have e : volume.real exceptional = π * (9/16 - F 1) -
      (∫ a in Three.domain, ‖2*a+1‖^2) - ∑' n, volume.real (layer (n+4)) := by
    rw [F_one]
    have hp := Real.pi_pos.ne'
    field_simp
    ring
  constructor
  · rintro rfl
    rw [← e]
    exact pending_limit
  · intro h
    have d := tendsto_nhds_unique pending_limit h
    rw [e] at d
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith only [d]

public theorem pending_zero_iff :
    Tendsto (fun n ↦ volume.real (pending n)) atTop (𝓝 0) ↔
      F 1 = 1 - (∑' q, volume.real (layer q)) / π := by
  have fin : volume exceptional ≠ ⊤ := measure_ne_top_of_subset sdiff_subset Interior.finite_M
  rw [full_measure_iff, ← measureReal_eq_zero_iff fin]
  exact ⟨fun h ↦ tendsto_nhds_unique pending_limit h, fun e ↦ by rw [← e]; exact pending_limit⟩

end
end MandelbrotArea.Periods
