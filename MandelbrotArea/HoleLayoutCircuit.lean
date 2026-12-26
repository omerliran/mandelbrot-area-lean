module

public import MandelbrotArea.HoleLayoutBasic

/-!
# Realizing a layout from the collars of ordinary holes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {P : ℂ → ℂ}

public theorem Holes.circuits (D : Holes Idx) (r ε : ℝ)
    (c : Collars D.exterior D.chart (fun _ => r) (fun _ => ε))
    (p : Projection D.exterior P) (o : IsOpen D.exterior) :
    ∃ S : Layout Idx, S.region = D.exterior ∧ S.chart = D.chart ∧
      S.proj = P ∧ S.radius = (fun _ => r) ∧ S.height = (fun _ => ε) := by
  obtain ⟨S,u,v,w,a,b⟩ := c.layout p o (compl_compl (⋃ i, D.hole i))
  exact ⟨S,u,w,v,a,b⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
