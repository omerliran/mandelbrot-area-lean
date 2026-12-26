module

public import MandelbrotArea.RayFoldBasic
import Mathlib.Topology.CompactOpen

/-!
# An initial range of radii for the rerouting
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M O : Set ℂ} {α : C(ℝ,ℂ)} {L ε : ℝ} {C₀ : ℝ × ℝ → ℂ} {w : ℝ → ℝ}
  {B₀ : C(Icc (0:ℝ) ε, C(I,ℂ))}

/-- Compactness of the path interval keeps the whole bypass in the
chosen neighborhood for every sufficiently small radius. -/
public theorem Bypass.limit (b' : Bypass M α C₀ ε B₀) (p : 0 < ε)
    (e : Taper C₀ L O w) (o : IsOpen O) (y : α 0 ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ (∀ r ∈ Icc 0 δ, w r = r) ∧
      ∀ r : Icc (0:ℝ) ε, r.val ≤ δ → ∀ t, B₀ r t ∈ O := by
  let z : Icc (0:ℝ) ε := ⟨0,le_rfl,p.le⟩
  have a : MapsTo (B₀ z) univ O := by
    intro t _
    rwa [b'.zero z rfl t]
  have v : ∀ᶠ r in 𝓝 z, MapsTo (B₀ r) univ O :=
    B₀.continuous.continuousAt.eventually (ContinuousMap.eventually_mapsTo isCompact_univ o a)
  obtain ⟨R,u,k⟩ := Metric.mem_nhds_iff.mp v
  obtain ⟨s,q,g⟩ := Metric.mem_nhds_iff.mp e.start
  obtain ⟨δ,d,h⟩ := exists_between (lt_min p (lt_min q u))
  refine ⟨δ,d,h.trans_le (min_le_left _ _),?_,?_⟩
  · intro r hr
    apply g
    rw [mem_ball_zero_iff,Real.norm_of_nonneg hr.1]
    exact hr.2.trans_lt (h.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  intro r hr t
  have m : r ∈ ball z R := by
    change (r.val : ℝ) ∈ ball 0 R
    rw [mem_ball_zero_iff,Real.norm_of_nonneg r.property.1]
    exact hr.trans_lt (h.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  exact k m (mem_univ t)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
