module

public import MandelbrotArea.StripAnchorBasic

/-!
# Lifting a clipped strip with a prescribed anchor
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {P : ℂ → ℂ} {V : Set ℂ} {R : ℝ} {x z : ℂ}

public theorem Layout.anchor (S : Layout Idx) (i : Idx)
    (q : Projection (punctured V R) P) (k : V.Finite) (p : 0 < R)
    (b₀ : V ⊆ ball (0:ℂ) R) (m : Disjoint S.region V)
    (v : z ∈ band 1) (w : x ∈ disk) (e : P x = radialCut R (S.strip i z)) :
    ∃ Γ, Anchors S P i R Γ ∧ Γ z = x := by
  have off : MapsTo (S.strip i) (band 1) Vᶜ :=
    fun _ h ↦ disjoint_left.mp m (S.strip_in i h)
  have into := (radialCut_maps p b₀ le_rfl (lt_two_mul_self p)).comp off
  have cont := (radialCut_cont p).comp_continuousOn (S.strip_reg i).continuousOn
  obtain ⟨Γ, c, d, h, a⟩ := q.cont_lift (punctured_open _ _ k) (band_open 1)
    (band_simple zero_lt_one) cont into v w e
  exact ⟨Γ, ⟨c, d, h⟩, a⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
