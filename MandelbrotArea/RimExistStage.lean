module

public import MandelbrotArea.RimExistBasic

/-!
# Agreement over a stage exterior and exclusion of critical values
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {r s : ℝ} {m j n u : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}
  {B : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {k₀ : ℕ}

public theorem AtStage.exterior (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock r b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (p : u+j ≤ 8*(m+1)) :
    EqOn (P ∘ quad x)^[j] (quad x)^[j] ((P ∘ quad x)^[j] ⁻¹' B.region) ∧
    ((P ∘ quad x)^[j] ⁻¹' B.region) = ((quad x)^[j] ⁻¹' B.region) ∧
    ∀ i : ℕ, 0 < i → i ≤ j → (quad x)^[i] 0 ∉ B.region := by
  have pre (i : ℕ) (q : i ≤ j) :
      (P ∘ quad x)^[i] ⁻¹' B.region = (quad x)^[i] ⁻¹' B.region := by
    have a := d.agree ((Nat.add_le_add_left q u).trans p)
    rw [h.1,preimage_compl,preimage_compl,a.1]
  refine ⟨?_,pre j le_rfl,?_⟩
  · rw [pre j le_rfl,h.1]
    exact (d.agree p).2.2.mono (fun _ k l => k (interior_subset l))
  intro i _ q t
  have y : (0:ℂ) ∈ (P ∘ quad x)^[i] ⁻¹' B.region := by
    rw [pre i q]
    exact t
  apply disjoint_left.mp B.avoids_marks (show (P ∘ quad x)^[i] 0 ∈ B.region from y)
  rw [e]
  exact d.cycle.maps.iterate i ⟨0,Nat.zero_le _,rfl⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
