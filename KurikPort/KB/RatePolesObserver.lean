module

public import KB.RatePoles
public import KB.RateObserver

/-!
# A single bounded observer for the mass and the terminal push defect

The exception at each pole is finite, so a witness is measurable even
when its values at the marks have not been specified.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Kurik.Rate

theorem Witness.measurable_of_poles {c L : ℂ} {N : ℕ} {Q : ℂ → ℂ}
    (h : Witness c N L Q) : Measurable Q := by
  obtain ⟨a, _, _, _, he⟩ := h
  have hm : Measurable (kernel (fun i : Fin N => x c i.val) a) := by
    unfold kernel
    fun_prop
  refine hm.measurable_of_countable_ne ((countable_range (fun i : Fin N => x c i.val)).mono ?_)
  intro z hz
  by_contra hn
  exact hz (he z hn).symm

/-- No separate measurability, disk selection or defect assumptions
are required for a normalized finite-orbit witness. -/
theorem Phases.exists_push_observer {c : ℂ} (P : Phases c) (n : ℕ)
    {L : ℂ} {Q : ℂ → ℂ} (hw : Witness c (P.p n) L Q) (hi : Integrable Q) (hm : mass Q = 1)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hpush : 1 - mass ((MLC.Quad.push c)^[T] Q) ≤ ε) :
    ∃ D z, IsPushDefect c Q T D ∧
      Observer (marks c (P.p n)) (fun w => ‖Q w‖) D ε z ∧
      ‖z‖ ≤ 32 * diam (P.X 0 0) ∧
      ∀ i < P.p n, P.δ / 64 * diam (P.X n i) ≤ ‖z - x c i‖ := by
  obtain ⟨S, hS, hs, hmass, hgood⟩ := P.half_mass_region n hw hi hm
  obtain ⟨D, hD⟩ := exists_push_defect c hw.measurable_of_poles hi T
  have hdm : (∫ z, D z) ≤ ε := by rwa [hD.integral, hm]
  have hp : 0 < P.p n := by
    induction n with
    | zero => rw [P.start]; exact Nat.zero_lt_one
    | succ n _ => exact (Nat.zero_le _).trans_lt (P.lt n)
  have hne : (marks c (P.p n)).Nonempty := ⟨_, mem_range_self (⟨0, hp⟩ : Fin (P.p n))⟩
  have hc : IsClosed (marks c (P.p n)) := (finite_range _).isClosed
  obtain ⟨z, hz, ho⟩ := exists_observer_of_le hne hc hS hs hi.norm
    (fun _ => norm_nonneg _) hm.le hmass hD.integrable hD.nonneg hdm hε
  exact ⟨D, z, hD, ho, hgood z hz⟩

end MandelbrotArea.Kurik.Rate
