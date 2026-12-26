module

public import KB.RateFailure

/-! # A failed record estimate selects nearly lossless tests at all depths -/

@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric Filter
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases
variable {c : ℂ} (P : Phases c)

def HasRecords : Prop :=
  ∃ γ : ℝ, 1 < γ ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ n, N < n ∧ P.Record γ n ∧ γ ^ n * P.ρ n < ε

structure Test (i : ℕ) where
  n : ℕ
  L : ℂ
  Q : ℂ → ℂ
  D : ℂ → ℝ
  z : ℂ
  hn : 3 ≤ n
  witness : Witness c (P.p n) L Q
  integrable : Integrable Q
  unit : mass Q = 1
  defect : IsPushDefect c Q (P.p (n+i) - P.p n) D
  obs : Observer (marks c (P.p n)) (fun w => ‖Q w‖) D ((1/2 : ℝ)^i) z
  bounded : ‖z‖ ≤ 32 * diam (P.X 0 0)
  far : ∀ k < P.p n, P.δ / 64 * diam (P.X n k) ≤ ‖z - x c k‖

theorem tests_of_no_records (hf : ¬ P.HasRecords) : Nonempty (∀ i : ℕ, P.Test i) := by
  have H (i : ℕ) : Nonempty (P.Test i) := by
    have le : (1/2 : ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hε : 0 < (1/2 : ℝ)^i := by positivity
    have hs : ¬ P.BlockLoss i (1 - (1/2 : ℝ)^i) :=
      fun h => hf (P.late_records h (sub_nonneg.mpr le) (sub_lt_self _ hε))
    obtain ⟨n, L, Q, hn, hw, hi, hm, hh⟩ := P.unit_counterexample hs
    obtain ⟨D, z, hD, hz, hb, hfar⟩ := P.exists_push_observer n hw hi hm
      (P.p (n+i)-P.p n) hε (by linarith only [hh])
    exact ⟨⟨n, L, Q, D, z, hn, hw, hi, hm, hD, hz, hb, hfar⟩⟩
  exact ⟨fun i => Classical.choice (H i)⟩

end MandelbrotArea.Kurik.Rate.Phases
