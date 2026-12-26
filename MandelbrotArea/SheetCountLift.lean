module

public import MandelbrotArea.SheetCountBasic

/-!
# Realizing the same inverse tip over a fixed target cap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m j : ℕ} {x z a : ℂ} {P : ℂ ≃ₜ ℂ} {U : Set ℂ}
  {γ η : C(I,ℂ)} {f : ℂ → ℂ}

/-- Change the projected cap inside the target chart, then lift that
homotopy to retain the two original inverse endpoints. -/
public theorem tipValues_of_cap
    (h : OpenCap ((P ∘ quad x)^[j] ⁻¹' labels m x) ((P ∘ quad x)^[j] ⁻¹' U) a γ)
    (d : CapChart (labels m x) U z f) (b : (P ∘ quad x)^[j] a ∈ labels m x)
    (k : OpenCap (labels m x) U z η) (e : (P ∘ quad x)^[j] (γ 1) = η 1)
    (c : Cycles m x P) (p : 0 < m) : γ 1 ∈ tipValues x P j a η := by
  have t := h.project
  have u : (P ∘ quad x)^[j] a ∈ U := t.start ▸ t.inside 0
  rw [(d.unique _ u).mp b] at t
  have s := t.same k d ((project_iterate x P j γ 1).trans e)
  obtain ⟨τ,w,q⟩ := c.lift_iterate p j s
  exact ⟨τ, w.zero.trans h.start, w.one, q⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
