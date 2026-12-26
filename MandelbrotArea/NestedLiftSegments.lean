module

public import MandelbrotArea.NestedLiftBasic
import Mathlib.Tactic.FunProp

/-!
# Segments and based loop contractions in the covering disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {x y : ℂ} {β : I → ℂ}

private theorem disk_mix (a : x ∈ disk) (b : y ∈ disk) (t : I) :
    (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ disk :=
  convex_ball (0 : ℂ) 1 a b (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

public theorem disk_path (a : x ∈ disk) (b : y ∈ disk) :
    ∃ γ : I → ℂ, Continuous γ ∧ (∀ t, γ t ∈ disk) ∧ γ 0 = x ∧ γ 1 = y :=
  ⟨fun t => (1 - (t : ℝ)) • x + (t : ℝ) • y, by fun_prop, disk_mix a b,
    by simp, by simp⟩

/-- Interpolate towards the base point, holding both ends of the loop fixed. -/
public theorem disk_path_contract (c : Continuous β) (m : ∀ t, β t ∈ disk) (e : β 0 = β 1) :
    ∃ H : I × I → ℂ, Continuous H ∧ (∀ q, H q ∈ disk) ∧
      (∀ t, H (0,t) = β t) ∧ (∀ t, H (1,t) = β 0) ∧
      (∀ t, H (t,0) = β 0) ∧ (∀ t, H (t,1) = β 0) := by
  refine ⟨fun q => (1 - (q.1 : ℝ)) • β q.2 + (q.1 : ℝ) • β 0, by fun_prop,
    fun q => disk_mix (m q.2) (m 0) q.1, ?_, ?_, ?_, ?_⟩
  · intro t
    simp
  · intro t
    simp
  · intro t
    simp only [← add_smul, sub_add_cancel, one_smul]
  · intro t
    simp only [← e, ← add_smul, sub_add_cancel, one_smul]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
