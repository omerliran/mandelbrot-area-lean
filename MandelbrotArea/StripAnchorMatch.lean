module

public import MandelbrotArea.StripAnchorBasic

/-!
# Matching an anchored strip lift along the open part of a path
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {P : ℂ → ℂ} {V : Set ℂ} {R : ℝ} {t : I} {L : I → ℂ}
  {Idx : Type} {S : Layout Idx} {i : Idx} {Γ : ℂ → ℂ} {φ : I → ℂ}

public theorem Anchors.match_path (h : Anchors S P i R Γ) (p : 0 < R)
    (q : Projection (punctured V R) P) (k : V.Finite)
    (c : Continuous L) (w : ∀ t, L t ∈ disk)
    (m : MapsTo (P ∘ L) (Ioo 0 1) (ball 0 R))
    (f : ContinuousOn φ (Ioo 0 1)) (j : MapsTo φ (Ioo 0 1) (band 1))
    (e : EqOn (S.strip i ∘ φ) (P ∘ L) (Ioo 0 1))
    (t₀ : t ∈ Ioo 0 1) (z₀ : L t = Γ (φ t)) :
    EqOn L (Γ ∘ φ) (Ioo 0 1) := by
  have d : LiftsOn P (Ioo 0 1) (P ∘ L) L :=
    ⟨c.continuousOn,fun _ _ => w _,fun _ _ => rfl⟩
  refine d.unique ((LiftsOn.pre h f j).congr ?_) q (punctured_open _ _ k)
    isPreconnected_Ioo t₀ z₀
  intro u a
  exact (congrArg (radialCut R) (e a)).trans (radialCut_fix p (mem_ball_zero_iff.mp (m a)).le)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
