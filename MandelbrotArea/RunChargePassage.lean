module

public import MandelbrotArea.RunChargeBasic

/-!
# A normalized physical passage for each significant run
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m j : ℕ} {S : Layout (Fin (m+1))}
  {L : ℝ → ℂ} {J₀ : Set ℝ} {γ : C(I,ℂ)}

public theorem Significant.passage
    (v : Significant S (P ∘ quad x)^[j] L J₀ γ)
    (t : Cycles m x P) (a : 0 < m) (e : S.marks = labels m x)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    ∃ (R : Passage S) (g : ℂ → ℂ), PhysicalSheet S (P ∘ quad x)^[j] g ∧
      FullClass (P ∘ quad x)^[j] g R.start R.finish (1/4) γ := by
  have start : (P ∘ quad x)^[j] (γ 0) ∈ S.marks := by
    obtain ⟨_, _, _, _, _, _, _, _, _, join, _, _, _, _, mark, _, rfl⟩ := v.1
    rwa [join.zero]
  obtain ⟨i, hi⟩ := start
  have p : (0 : ℝ) < 1/4 := by norm_num
  have q : (1 : ℝ)/4 < 1/2 := by norm_num
  obtain ⟨X, Y, G, label, sheet, full⟩ := v.1.witness t e d hi.symm p q
  have ne : X ≠ Y := (full.peripheral_iff sheet d p q t a e).not.mp v.2.2
  obtain ⟨R, g, _, physical, run⟩ := full.normalize sheet label ne
  exact ⟨R, g, physical, run⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
