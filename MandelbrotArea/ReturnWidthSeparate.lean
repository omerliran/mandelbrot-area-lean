module

public import MandelbrotArea.ReturnWidthBasic

/-!
# A strip approaching a separated disk cannot change sign under translation
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {K : Set ℂ} {g : ℂ → ℂ} {h p : ℝ}

public theorem Approaches.no_negative (a : Approaches g K) (u : 0 < h)
    (d : IsCompact K) (v : Disjoint K (Neg.neg ⁻¹' K)) :
    ¬ ∀ z ∈ band h, g (z+p) = -g z := by
  intro e
  obtain ⟨U,V,o,q,s,t,b⟩ := normal_separation d.isClosed (d.isClosed.preimage continuous_neg) v
  have sub : K ⊆ U ∩ (Neg.neg ⁻¹' V) := by
    intro z i
    exact ⟨s i,t (show -z ∈ Neg.neg ⁻¹' K by simpa using i)⟩
  obtain ⟨δ,r,m⟩ := a _ (o.inter (q.preimage continuous_neg)) sub
  obtain ⟨z,j⟩ := (band_connected (lt_min u r)).nonempty
  have k := band_thin (min_le_right h δ) j
  have l := (m ((band_shift z p δ).mpr k)).1
  rw [e z (band_thin (min_le_left h δ) j)] at l
  exact disjoint_left.mp b l (m k).2

end MandelbrotArea.Periods.Renorm.Coverage.Surface
