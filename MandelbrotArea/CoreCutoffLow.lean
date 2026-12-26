module

public import MandelbrotArea.CoreCutoffBasic

/-!
# Vanishing of the inner cutoff in a full low strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {χ : ℂ → ℝ}

public theorem InnerCut.low {S : Layout Idx} (h : InnerCut S χ) (i : Idx) :
    ∃ η > 0, ∀ z ∈ band η, χ (S.strip i z) = 0 := by
  let V := {z | χ (S.chart i (wind z)) = 0}
  have per : Repeats 1 V := by
    intro z
    have e : wind (z + 1) = wind z := by simpa using wind_add z 1
    simp only [V, mem_ofPred_eq, Complex.ofReal_one, e]
  have p := S.collars.port i
  have near (x : ℂ) (k : x ∈ axis) : ∀ᶠ z in 𝓝 x, 0 < z.im → z ∈ V := by
    have j : wind x ∈ ball 0 (S.radius i) :=
      mem_ball_zero_iff.mpr ((wind_unit k).trans_lt p.large)
    have c := ((p.analytic _ j).comp (wind_reg x)).continuousAt
    have w : S.chart i (wind x) ∈ S.regionᶜ := p.missing _ (wind_unit k).le
    filter_upwards [c.eventually (h.near_holes _ w)] with z l _ using l
  obtain ⟨δ,d,v⟩ := per.uniform one_pos near
  obtain ⟨η,e,_,m⟩ := (S.turn i).fills (S.endLift i).toBank
    (lt_min d p.thick) (min_le_right _ _)
  refine ⟨η,e,?_⟩
  intro z j
  obtain ⟨x,k,rfl⟩ := m j
  rw [Layout.strip, (S.turn i).project_adjust S.cover (S.endLift i)
    (band_thin (min_le_right _ _) k)]
  exact v (band_thin (min_le_left _ _) k)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
