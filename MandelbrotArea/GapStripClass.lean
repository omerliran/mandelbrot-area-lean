module

public import MandelbrotArea.GapStripBasic

/-!
# The full peripheral class determines the departure edge of the gap chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {x : ℂ} {j m n k : ℕ} {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ}
  {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B : Layout (Fin (m+1))}
  {H : ℂ → ℂ} {i u : Fin (m+1)} {η ξ₀ : C(I,ℂ)} {ν : I → ℂ}

public theorem RimLift.chart_of_class {X Y : Side B}
    (p : RimLift B (P ∘ quad x)^[j] H η ν) (q : RimLift B (quad x)^[j] H η ν)
    (v : AtStage B x ψ φ s₀ G k 0) (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = labels m x) (a₁ : X.atLabel i) (a₂ : Y.atLabel u)
    (z₀ : LowStart X ν) (z₁ : LowFinish Y ν)
    (h₀ : FullClass (P ∘ quad x)^[j] H X Y (1/4) ξ₀) :
    ∃ F ζ, GapChart B i u (quad x)^[j] (markSet m x P j) η ξ₀ F ζ := by
  have per := h₀.peripheral_iff p.sheet (v.disjoint_islands d)
    (by norm_num) (by norm_num) d.cycle d.pos e
  rw [e] at per
  obtain ⟨F, ζ, sheet, strip, along, low, high⟩ := q.strip_arc a₂ z₀ z₁
  refine ⟨F, ζ, sheet, strip, along, ?_, fun h => high (per.not.mp h)⟩
  intro h
  have eq := per.mp h
  exact ⟨a₁.unique (eq.symm ▸ a₂), low eq⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
