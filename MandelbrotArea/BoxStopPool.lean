module

public import MandelbrotArea.BoxStopBasic

/-!
# A common pool of stopped codes per starting label
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n k h₀ : ℕ} {ψ φ : ℂ → ℂ} {s δ θ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B : Layout (Fin (m+1))}

public theorem base_pool
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0)
    (width : ∀ i, B.width i ≤ θ) (o : 0 < θ) (r : 0 < h₀) :
    ∃ Z, B.codePool x P m h₀ θ Z := by
  have e := AtStage.marks_eq c
  choose! Z size stop using fun a (ha : a ∈ labels m x) =>
    B.stopped_codes (t.disjoint_islands z) z.cycle z.pos e width o r ha 8
  refine ⟨Z,fun a ha => ⟨size a ha,?_⟩⟩
  intro L w link tr keep
  obtain ⟨w',h,-,-,len,matchWord⟩ := stop a ha L w link tr
    (fun u => keep (.inl u)) (fun u => keep (.inr u))
  rw [e] at matchWord
  exact ⟨w',h,len,matchWord⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
