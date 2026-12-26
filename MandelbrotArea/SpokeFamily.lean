module

public import MandelbrotArea.SpokeBasic

/-!
# Branch choices shared across radial connectors
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a x y : ℂ} {T : Set ℂ}

/-- Pointwise glue, continuity only along each member is needed. -/
public theorem branch_family {A : ℂ → Set ℂ}
    (b : ∀ z ∈ T, ∃ F, BranchOn a (A z) F ∧ F x = y)
    (u : ∀ z ∈ T, ∀ w ∈ T, ∀ q ∈ A z, q ∈ A w → q ≠ x → z = w) :
    ∃ G, ∀ z ∈ T, BranchOn a (A z) G := by
  let G (q : ℂ) := if h : ∃ z ∈ T, q ∈ A z then
    (b h.choose h.choose_spec.1).choose q else y
  refine ⟨G, ?_⟩
  intro z hz
  have e : EqOn G (b z hz).choose (A z) := by
    intro q hq
    have h : ∃ w ∈ T, q ∈ A w := ⟨z,hz,hq⟩
    unfold G
    rw [dite_eq_left h]
    rcases eq_or_ne q x with rfl | n
    · exact (b _ h.choose_spec.1).choose_spec.2.trans (b z hz).choose_spec.2.symm
    have r := u _ h.choose_spec.1 z hz q h.choose_spec.2 hq n
    subst z
    rfl
  have d := (b z hz).choose_spec.1
  refine ⟨d.cont.congr e, ?_⟩
  intro q hq
  rw [e hq, d.sq q hq]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
