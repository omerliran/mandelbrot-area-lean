module

public import MandelbrotArea.SingleCutBasic
public import MandelbrotArea.SlitFoldReverse
import MandelbrotArea.PrimaryLiftSame
import MandelbrotArea.FiniteExteriorRepresentative

/-!
# Reversing late paths and their lifted edges
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m j : ℕ} {x a c : ℂ} {M : Set ℂ} {P : ℂ ≃ₜ ℂ}
  {γ η : C(I,ℂ)} {β : ℕ → C(ℝ,ℂ)}

public theorem Same.back (v : Same M γ η) : Same M (reverseMarks γ) (reverseMarks η) := by
  obtain ⟨F, t, s, e, i, j, avoid⟩ := v.square
  refine same_square (fun z ↦ F (z.1,unitInterval.symm z.2))
    (t.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))
    (fun u ↦ s _) (fun u ↦ e _) ?_ ?_ ?_
  · intro u
    simpa [reverseMarks] using j u
  · intro u
    simpa [reverseMarks] using i u
  · intro z p q
    exact avoid (z.1,unitInterval.symm z.2)
      (mt unitInterval.symm_eq_zero.mp q) (mt unitInterval.symm_eq_one.mp p)

public theorem late_back (v : γ ∈ late M β) : reverseMarks γ ∈ late M β := by
  refine ⟨v.1.back, ?_⟩
  filter_upwards [v.2] with n h
  obtain ⟨η, eq, avoid⟩ := h
  exact ⟨reverseMarks η, eq.back, fun t p q ↦ avoid (unitInterval.symm t)
    (mt unitInterval.symm_eq_zero.mp q) (mt unitInterval.symm_eq_one.mp p)⟩

public theorem webGraph.back (v : webGraph m x P β j a c) : webGraph m x P β j c a := by
  obtain ⟨ne, γ, rfl, rfl, pass⟩ := v
  refine ⟨ne.symm, reverseMarks γ, by simp [reverseMarks], by simp [reverseMarks], ?_⟩
  have eq : (projectPath x P)^[j] (reverseMarks γ) =
      reverseMarks ((projectPath x P)^[j] γ) := by
    apply ContinuousMap.ext
    intro t
    rw [project_iterate]
    exact (project_iterate x P j γ (unitInterval.symm t)).symm
  rw [eq]
  exact late_back pass

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
