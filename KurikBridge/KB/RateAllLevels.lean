module

public import KB.RateExponential

/-!
# Uniform loss from every starting level

Three initial levels suffice to reach the range in which the fixed
three-mark seed and the test sequence were defined. Pushforward does
not increase mass during these initial levels.
-/

public section
open Function MeasureTheory
open MLC.Quad (push)

namespace MandelbrotArea.Kurik.Rate.Phases

theorem all_levels_loss {c : ℂ} (P : Phases c) :
    ∃ d : ℕ, 0 < d ∧ ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
      ∀ (n : ℕ) (L : ℂ) (Q : ℂ → ℂ), Witness c (P.p n) L Q →
        Integrable Q → mass ((push c)^[P.p (n+d) - P.p n] Q) ≤ κ * mass Q := by
  obtain ⟨d, hd, κ, hk, hk', h⟩ := P.uniform_loss
  refine ⟨3+d, by omega, κ, hk, hk', fun n L Q hw hi => ?_⟩
  let m := n+3
  have hp := (strictMono_nat_of_lt_succ P.lt).monotone
  have h1 := hp (show n ≤ m by unfold m; omega)
  have h2 := hp (show m ≤ m+d by omega)
  let t := P.p m - P.p n
  have he : P.p (n+(3+d)) - P.p n = P.p (m+d) - P.p m + t := by
    rw [← Nat.add_assoc]
    change P.p (m+d) - P.p n = P.p (m+d) - P.p m + (P.p m - P.p n)
    omega
  have hw' := hw.iterate (P.positive_period n) P.nonreturn t
  rw [show P.p n + t = P.p m from Nat.add_sub_of_le h1] at hw'
  have hh := iterate_push_data c hw.measurable_of_poles hi t
  rw [he, iterate_add_apply]
  exact (h m L _ (Nat.le_add_left 3 n) hw' hh.2.1).trans (mul_le_mul_of_nonneg_left hh.2.2 hk)

end MandelbrotArea.Kurik.Rate.Phases
