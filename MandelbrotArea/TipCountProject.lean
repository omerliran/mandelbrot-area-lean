module

public import MandelbrotArea.TipCountBasic

/-!
# Projecting terminal values through one step of a lift
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {γ : C(I,ℂ)}

public theorem tipValues_step (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (a : ℂ) (γ : C(I,ℂ)) :
    MapsTo (P ∘ quad x) (tipValues x P (j+1) a γ)
      (tipValues x P j ((P ∘ quad x) a) γ) := by
  rintro _ ⟨τ,rfl,rfl,e⟩
  rw [iterate_succ_apply] at e
  exact ⟨projectPath x P τ,rfl,rfl,e⟩

public theorem tipValues_double (c : Cycles m x P) (v : γ 1 ∉ labels m x) (j : ℕ) (a : ℂ) :
    (tipValues x P (j+1) a γ).ncard ≤ 2 * (tipValues x P j ((P ∘ quad x) a) γ).ncard := by
  have zero : (0:ℂ) ∈ labels m x := ⟨0,Nat.zero_le _,rfl⟩
  have mark : P x ∈ labels m x := by simpa [quad] using c.maps zero
  have off (n : ℕ) : (P ∘ quad x)^[n] (P x) ∉ tipValues x P j ((P ∘ quad x) a) γ := by
    intro h
    apply v
    rw [← tipValues_off h]
    exact c.maps.iterate j (c.maps.iterate n mark)
  obtain ⟨fin,e⟩ := inverse_regular_size (tipValues_finite _ _ _ _ _) off 1
  rw [iterate_one] at fin e
  rw [pow_one] at e
  exact (ncard_le_ncard (tipValues_step x P j a γ) fin).trans_eq e

end MandelbrotArea.Periods.Renorm.Coverage.Surface
