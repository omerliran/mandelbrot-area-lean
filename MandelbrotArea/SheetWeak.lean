module

public import MandelbrotArea.SheetBasis
public import MandelbrotArea.RimReturnGapNearOrbit
import MandelbrotArea.PeriodicRoots

/-!
# Unbounded exact periods from weakly repelling returns

Only strict repulsion is used. A repeated return has multiplier modulus
at least that of the minimal cycle, while bounded periods give only
finitely many possible strictly repelling multipliers.
-/

open Filter Function
open scoped Topology

namespace MandelbrotArea.Periods.Sheets

open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep

private lemma short_gap (c : ℂ) (N : ℕ) :
    ∀ᶠ s in 𝓝 (1 : ℝ), ∀ n ∈ Finset.range N, ∀ z ∈ Susceptibility.fixed c (n+1),
      1 < ‖mulAt c z (n+1)‖ → s < ‖mulAt c z (n+1)‖ := by
  refine (eventually_all_finset _).mpr fun n _ ↦ (eventually_all_finset _).mpr fun z _ ↦ ?_
  by_cases rep : 1 < ‖mulAt c z (n+1)‖
  · exact (eventually_lt_nhds rep).mono fun _ below _ ↦ below
  · exact Eventually.of_forall fun _ h ↦ (rep h).elim

/-- Repelling returns with multiplier moduli arbitrarily close to one give
exact cycles of unbounded period below any prescribed multiplier bound. -/
public theorem weak_periods {c : ℂ}
    (h : ∀ η : ℝ, 0 < η → ∃ z q, NearlyNeutral.Cycle c z q η)
    (S : ℝ) (one : 1 < S) (N : ℕ) :
    ∃ (n : ℕ) (z : ℂ), N < n+1 ∧ ExactMark c z (n+1) ∧
      1 < ‖mulAt c z (n+1)‖ ∧ ‖mulAt c z (n+1)‖ < S := by
  have above : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin
  obtain ⟨s,lo,gap,hi⟩ := (above.and
    (((short_gap c N).and (eventually_lt_nhds one)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨z,q,t⟩ := h (s-1) (sub_pos.mpr lo)
  have per : IsPeriodicPt (quad c) q z := t.returns
  obtain ⟨n,hn⟩ : ∃ n, minimalPeriod (quad c) z = n+1 :=
    Nat.exists_eq_succ_of_ne_zero (per.minimalPeriod_pos t.pos).ne'
  have mark : ExactMark c z (n+1) := by
    rw [← hn]
    refine ⟨isPeriodicPt_minimalPeriod _ _,fun j hj early ret ↦ ?_⟩
    exact early.not_ge ((show IsPeriodicPt (quad c) j z from ret).minimalPeriod_le hj)
  obtain ⟨k,hk⟩ : n+1 ∣ q := hn ▸ per.minimalPeriod_dvd
  have power : ‖mulAt c z q‖ = ‖mulAt c z (n+1)‖ ^ k := by
    rw [hk,NeutralCycle.weight_pow mark.1,norm_pow]
  have rep : 1 < ‖mulAt c z (n+1)‖ := by
    apply lt_of_not_ge
    intro le
    exact (pow_le_one₀ (norm_nonneg _) le).not_gt (t.repels.trans_eq power)
  have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ t.pos)
  have near : ‖mulAt c z (n+1)‖ < s :=
    (le_self_pow₀ rep.le kp.ne').trans_lt
      (power.symm.trans_lt (t.close.trans_eq (by rw [add_comm,sub_add_cancel])))
  refine ⟨n,z,?_,mark,rep,near.trans hi⟩
  apply lt_of_not_ge
  intro short
  exact near.not_ge (gap n (Finset.mem_range.mpr (Nat.lt_of_succ_le short)) z
    ((Susceptibility.fixed_iff (Nat.succ_pos n)).mpr mark.1) rep).le

end MandelbrotArea.Periods.Sheets
