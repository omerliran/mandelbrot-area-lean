module

public import MandelbrotArea.MultiplierArea
public import MandelbrotArea.BlockTest
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two sufficient tests for towers of little copies

The geometric input is a fixed region system. Existence of analytic
branches is proved locally and their radii enter the estimates explicitly.
The estimate on blocks is the remaining quantitative hypothesis.
-/

open Set Filter MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

public lemma first_center {U : ↑components} {a : ℂ} (ha : a ∈ U.val)
    (i : ℕ) (hi : i < period U - 1) : critical i a ≠ 0 := by
  intro e
  have h := orbit_from_zero a i
  have mem : a ∈ test (i+1) := ⟨0,h.1.trans e, by simp [h.2]⟩
  exact (mem_layer.mp (period_spec U ha)).2 (i+1) (by omega) mem

namespace Neighborhoods

variable {W : Neighborhoods} {c : ℂ}

namespace Tower

/-- Branch data for each of the actual components of a tower. -/
public structure Charts (T : W.Tower c) where
  a : ℕ → ℂ
  R : ℕ → ℝ
  mem : ∀ j, a j ∈ (T.component j).val
  chart : ∀ j, Branch (a j) (period (T.component j) - 1) (R j)

public theorem charts_exist (T : W.Tower c) : Nonempty T.Charts := by
  choose a mem eq using T.center
  have ex (j) := branch_exists (eq j) (first_center (mem j))
  choose R h using ex
  exact ⟨a,R,mem,fun j ↦ Classical.choice (h j)⟩

namespace Charts

variable {T : W.Tower c} (Z : T.Charts)

/-- A dimensionless bound obtained using just the radius and center
derivatives once the regions have been prescribed. -/
@[expose] public def ratio (j : ℕ) :=
  (W.scaleRadius (T.component j) *
    ‖centerDerivative (Z.a j) (period (T.component j) - 1)‖ / Z.R j)^2

public theorem comparison (j : ℕ) :
    volume.real (W.region (T.component j)) ≤ Z.ratio j * volume.real (T.component j).val := by
  let d := W.scaleRadius (T.component j)
  let J := ‖centerDerivative (Z.a j) (period (T.component j) - 1)‖
  have p := (Z.chart j).pos
  have h := (Z.chart j).area (Z.mem j)
  rw [← W.radius_area,ratio]
  change d^2*π ≤ (d*J/Z.R j)^2 * volume.real (T.component j).val
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = d^2 * (π * (Z.R j)^2) := by ring
    _ ≤ d^2 * (J^2 * volume.real (T.component j).val) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

public theorem linear {K : ℝ} (p : 0 < K)
    (le : ∀ᶠ j in atTop, Z.ratio j ≤ K*((j:ℝ)+1)) : W.LinearCover c := by
  refine ⟨T.component,K,T.distinct,p,T.hit,?_⟩
  filter_upwards [le] with j hj
  exact (Z.comparison j).trans (mul_le_mul_of_nonneg_right hj measureReal_nonneg)

public theorem no_blocks (b : BlockBound Z.ratio) : ¬ W.Thin c :=
  T.excluded Z.comparison b

end Charts
end Tower

/-- Either analytic estimate is sufficient. No assumption of a fixed
radius on all levels, or of nested regions, is used. -/
@[expose] public def Moderate (W : Neighborhoods) (c : ℂ) : Prop :=
  ∃ T : W.Tower c, (∃ Z : T.Charts, BlockBound Z.ratio) ∨
    ∃ K : ℕ → ℝ, (∀ j, W.Level (T.component j) (K j)) ∧
      BlockBound (fun j ↦ 4096*K j ^ 4)

public lemma Moderate.not_thin (h : W.Moderate c) : ¬ W.Thin c := by
  obtain ⟨T,h⟩ := h
  rcases h with ⟨Z,h⟩ | ⟨K,hk,b⟩
  · exact Z.no_blocks h
  · exact T.excluded (fun j ↦ (hk j).area) b

public theorem moderate_null (W : Neighborhoods) : volume {c | W.Moderate c} = 0 := by
  apply measure_mono_null (t := {c | ¬ W.Thin c}) _ (ae_iff.mp W.thin_ae)
  exact fun _ h ↦ Moderate.not_thin h

/-- This is conditional. The reduction from exceptional parameters to
the chosen set and the growth assertion on that set are both explicit. -/
public theorem gap_of_blocks (W : Neighborhoods) (I : Set ℂ)
    (reduce : volume (exceptional \ I) = 0)
    (estimate : ∀ c ∈ I, W.Moderate c) : Tendsto gridGap atTop (𝓝 0) := by
  have null : volume I = 0 := measure_mono_null estimate W.moderate_null
  rw [gap_zero_iff]
  apply measure_mono_null _ (measure_union_null null reduce)
  intro c hc
  by_cases h : c ∈ I
  · exact Or.inl h
  · exact Or.inr ⟨hc,h⟩

end Neighborhoods
end
end MandelbrotArea.Periods
