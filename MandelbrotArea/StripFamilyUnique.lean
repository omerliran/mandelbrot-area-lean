module

public import MandelbrotArea.StripFamilyBasic

/-!
# Uniqueness of a strip sheet and its full active set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {i : Idx} {x z : ℂ} {n : ℕ}
  {F G P : ℂ → ℂ} {R : ℝ}

public theorem OverStrip.equal (d : OverStrip B i x n F) (l : OverStrip B i x n G)
    (m₀ : Disjoint B.region (rawPost x n)) (k : z ∈ band 1) (e : F z = G z) :
    EqOn F G (band 1) := by
  refine raw_unique (x := x) n (band_convex 1).isPreconnected
    d.map.reg.continuousOn l.map.reg.continuousOn
    (fun w j => (d.over w j).trans (l.over w j).symm) ?_ k e
  intro w j
  rw [rawBad, mem_preimage, l.over w j]
  exact disjoint_left.mp m₀ (B.strip_in i j)

public theorem OverStrip.active_eq (d : OverStrip B i x n F) (l : OverStrip B i x n G)
    (m₀ : Disjoint B.region (rawPost x n)) (k : z ∈ band 1) (e : F z = G z)
    (a₀ : AnchoredBand B i x n P R) (A : Layout Idx) (h : ℕ) :
    a₀.active A h F = a₀.active A h G := by
  ext w
  simp only [AnchoredBand.active, mem_ofPred_eq]
  apply and_congr_right
  intro hw
  rw [d.equal l m₀ k e hw.1]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
