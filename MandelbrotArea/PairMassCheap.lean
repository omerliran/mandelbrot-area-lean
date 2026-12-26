module

public import MandelbrotArea.PairMassBasic

/-!
# Transverse cost of the inexpensive codes at each starting mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m h c₀ : ℕ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {d : DiskFrames (markSet m x P h) D χ}
  {L : ℝ → ℂ} {F : Set (ℝ → ℂ)} {Idx : Type} {U₁ : Finset ℂ}
  {Z₁ : ℂ → Finset (List C(I,ℂ))} {R₁ : Finset (ℂ × ℂ)}

public theorem cheapCodes_bound
    (d : DiskFrames (markSet m x P h) D χ) (a : ℂ)
    (Z : Finset (List C(I,ℂ))) (q : Z.card ≤ c₀)
    (A : Layout Idx) [Fintype (Lane A)] :
    A.transverse (fun L => ∃ ω ∈ Z, CheapCode d a ω ∧ ∃ b, CodeLeaf d a b ω L) ≤ 8*c₀ := by
  obtain ⟨W, cost, test⟩ := cheapCodes_test d a Z q
  have count : ∀ L, (∃ ω ∈ Z, CheapCode d a ω ∧ ∃ b, CodeLeaf d a b ω L) →
      TestCount W L 1 := by
    rintro L ⟨ω, mem, cheap, b, leaf⟩
    exact test ω mem cheap L b leaf
  simpa only [Nat.cast_one, one_pow, mul_one] using A.test_transverse cost count

public theorem coveredByCodes.split (v : coveredByCodes d F R₁ Z₁ L)
    (p : ∀ i ∈ R₁, i.1 ∈ U₁) :
    (∃ a ∈ U₁, ∃ ω ∈ Z₁ a, CheapCode d a ω ∧ ∃ b, CodeLeaf d a b ω L) ∨
    ∃ i ∈ R₁, L ∈ costlyLeaves d F i.1 i.2 (Z₁ i.1) := by
  obtain ⟨mem, i, hi, ω, hω, leaf⟩ := v
  by_cases low : CheapCode d i.1 ω
  · exact .inl ⟨i.1, p i hi, ω, hω, low, i.2, leaf⟩
  · exact .inr ⟨i, hi, mem, ω, hω, low, leaf⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
