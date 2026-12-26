module

public import MandelbrotArea.LaneRecordBasic

/-!
# A finite set of representatives chosen from the codes in use
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {n : ℕ}

public theorem finite_representatives {α β : Type} {T : Set β} {p : α → β → Prop}
    {r : α → α → Prop} (f : T.Finite) (b : T.ncard ≤ n)
    (e : ∀ x y z, z ∈ T → p x z → p y z → r x y) :
    ∃ H : Finset α, H.card ≤ n ∧ (∀ x ∈ H, ∃ z ∈ T, p x z) ∧
      ∀ x z, z ∈ T → p x z → ∃ y ∈ H, r x y := by
  let Z := {z ∈ T | ∃ x, p x z}
  have sub : Z ⊆ T := fun _ h => h.1
  let := (f.subset sub).fintype
  let pick (z : Z) := Classical.choose z.property.2
  have rep (z : Z) : p (pick z) z.val := Classical.choose_spec z.property.2
  refine ⟨Finset.univ.image pick,Finset.card_image_le.trans ?_,?_,?_⟩
  · rw [Finset.card_univ,Set.fintypeCard_eq_ncard]
    exact (ncard_le_ncard sub f).trans b
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨z.val,z.property.1,rep z⟩
  intro x z hz hx
  let u : Z := ⟨z,hz,x,hx⟩
  exact ⟨pick u,Finset.mem_image_of_mem pick (Finset.mem_univ u),e x _ z hz hx (rep u)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
