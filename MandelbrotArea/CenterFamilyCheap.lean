module

public import MandelbrotArea.CenterFamilyBasic

/-!
# One density for all inexpensive codes at the initial mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m h q c₀ : ℕ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ} {V₀ W₀ : ℂ → ℝ}

public theorem TestCount.increase (t : TestCount V₀ L q) (v : V₀ ≤ W₀) : TestCount W₀ L q := by
  obtain ⟨J, inside, apart, test⟩ := t
  exact ⟨J, inside, apart, fun i => (test i).increase v⟩

public theorem cheapCodes_test (d : DiskFrames (markSet m x P h) D χ)
    (a : ℂ) (Z : Finset (List C(I,ℂ))) (q : Z.card ≤ c₀) :
    ∃ W, StripCost W (8*c₀) ∧ ∀ ω ∈ Z, CheapCode d a ω →
      ∀ L b, CodeLeaf d a b ω L → TestCount W L 1 := by
  let T := Z.filter (CheapCode d a)
  have cheap (i : ↥T) : CheapCode d a i.val := (Finset.mem_filter.mp i.property).2
  unfold CheapCode at cheap
  choose W cost test using cheap
  obtain ⟨bound, le⟩ := StripCost.sum cost
  refine ⟨_, bound.mono ?_, ?_⟩
  · have size : (T.card : ℝ) ≤ c₀ :=
      Nat.cast_le.mpr ((Finset.card_filter_le Z (CheapCode d a)).trans q)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left size (show (0 : ℝ) ≤ 8 by norm_num)
  · intro ω mem low L b leaf
    let i : ↥T := ⟨ω, Finset.mem_filter.mpr ⟨mem, low⟩⟩
    exact (test i L b leaf).increase (le i)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
