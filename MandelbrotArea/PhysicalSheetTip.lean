module

public import MandelbrotArea.PhysicalSheetUnique

/-!
# Uniqueness of a lifted cap from its unmarked tip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {γ η : C(I,ℂ)}

/-- Agreement on the positive times extends to the possibly marked start. -/
public theorem push_tip (h : Cycles m x P)
    (e : (projectPath x P)^[j] γ = (projectPath x P)^[j] η)
    (a : ∀ t, t ≠ 0 → η t ∉ (P ∘ quad x)^[j] ⁻¹' labels m x) (b : γ 1 = η 1) :
    γ = η := by
  have tip : (1:I) ∈ Ioi (0:I) := zero_lt_one
  have eq : EqOn γ η (Ioi (0:I)) := by
    refine push_unique h j isPreconnected_Ioi γ.continuous.continuousOn
      η.continuous.continuousOn ?_ (fun t ht => a t (mem_Ioi.mp ht).ne') tip b
    intro t _
    rw [← project_iterate,← project_iterate,e]
  have all := eq.closure γ.continuous η.continuous
  rw [closure_Ioi' ⟨1,tip⟩] at all
  exact ContinuousMap.ext fun t => all (show t ∈ Ici (0:I) from unitInterval.nonneg')

public theorem push_tip_same (h : Cycles m x P) (p : 0 < m)
    (e : Same (labels m x) ((projectPath x P)^[j] γ) ((projectPath x P)^[j] η))
    (a : ∀ t, t ≠ 0 → η t ∉ (P ∘ quad x)^[j] ⁻¹' labels m x) (b : γ 1 = η 1) :
    Same ((P ∘ quad x)^[j] ⁻¹' labels m x) γ η := by
  obtain ⟨ξ,s,d⟩ := h.lift_iterate p j e
  exact push_tip h d a (s.one.trans b) ▸ s

end MandelbrotArea.Periods.Renorm.Coverage.Surface
