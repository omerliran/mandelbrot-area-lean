module

public import MandelbrotArea.CopyArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Coverage for towers of central components

The parameter-side hypotheses are given in terms of a fixed family of
regions. They can be used without assuming a straightening theorem in Lean.
Every tower with the stated return growth satisfies the linear estimate.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Neighborhoods
noncomputable section

variable (W : Neighborhoods)

/-- Incidence and increasing periods, without any geometric estimate.
The same family W is used for every tower. -/
public structure Tower (c : ℂ) where
  component : ℕ → ↑components
  hit : ∀ j, c ∈ W.region (component j)
  longer : StrictMono (fun j ↦ period (component j))
  center : ∀ j, ∃ a ∈ (component j).val, critical (period (component j) - 1) a = 0

namespace Tower

variable {W : Neighborhoods} {c : ℂ} (T : W.Tower c)

public lemma distinct : Function.Injective T.component :=
  fun _ _ e ↦ T.longer.injective (congrArg period e)

/-- A finite return bound at each stage exists unconditionally. -/
public theorem levels : ∃ K : ℕ → ℝ, ∀ j, W.Level (T.component j) (K j) := by
  apply Classical.axiomOfChoice
  intro j
  obtain ⟨_,ha,hc⟩ := T.center j
  exact W.level_exists ha hc

public theorem coverage {K : ℕ → ℝ} (h : ∀ j, W.Level (T.component j) (K j))
    {b : ℝ} (hb : 0 < b) (slow : ∀ᶠ j in atTop, K j ^ 4 ≤ b*((j:ℝ)+1)) :
    W.LinearCover c := by
  refine ⟨T.component,4096*b,T.distinct,by positivity,T.hit,?_⟩
  filter_upwards [slow] with j hj
  apply (h j).area.trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  linarith

/-- For every tower at a point satisfying Thin, even if the fourth powers
are irregular, their reciprocals must sum to a finite number. -/
public theorem summable {K : ℕ → ℝ} (h : ∀ j, W.Level (T.component j) (K j))
    (thin : W.Thin c) : Summable (fun j ↦ 1/(K j)^4) := by
  have sm := (thin T.component T.distinct T.hit).mul_left 4096
  refine sm.of_nonneg_of_le (fun j ↦ by positivity) ?_
  intro j
  have p : 0 < K j := zero_lt_one.trans_le (h j).one_le
  have v : 0 < volume.real (W.region (T.component j)) :=
    ENNReal.toReal_pos (W.pos _) (W.finite _)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) v]
  linarith [(h j).area]

end Tower

/-- No pointwise bounds or choices of a common sequence are needed for
the almost-everywhere statement. -/
public theorem inverse_fourth_ae :
    ∀ᵐ c : ℂ ∂volume, ∀ T : W.Tower c, ∀ K : ℕ → ℝ,
      (∀ j, W.Level (T.component j) (K j)) → Summable (fun j ↦ 1/(K j)^4) := by
  filter_upwards [W.thin_ae] with c h T K hk
  exact T.summable hk h

public theorem slow_towers_null :
    volume {c | ∃ (T : W.Tower c) (K : ℕ → ℝ) (b : ℝ),
      (∀ j, W.Level (T.component j) (K j)) ∧ 0 < b ∧
      ∀ᶠ j in atTop, K j ^ 4 ≤ b*((j:ℝ)+1)} = 0 := by
  refine measure_mono_null ?_ W.linear_null
  rintro c ⟨T,_,_,h,p,l⟩
  exact T.coverage h p l

end
end MandelbrotArea.Periods.Neighborhoods
