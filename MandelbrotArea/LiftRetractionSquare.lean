module

public import MandelbrotArea.LiftRetractionBasic

/-!
# Moving a lifted path by a homotopy with fixed endpoints
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {P : ℂ → ℂ} {U B : Set ℂ} {L : I → ℂ} {H : I × I → ℂ}

public theorem Projection.move_path (p : Projection U P) (o : IsOpen U)
    (c : Continuous L) (d : ∀ t, L t ∈ disk)
    (a : Continuous H) (m : ∀ b, H b ∈ U)
    (e : ∀ t, H (0,t) = P (L t))
    (l : ∀ s, H (s,0) = P (L 0)) (r₀ : ∀ s, H (s,1) = P (L 1))
    (f : ∀ t, H (1,t) ∈ B) : JoinedIn (overIsland P B) (L 0) (L 1) := by
  have row : Continuous (fun t : I => H (1,t)) :=
    a.comp (continuous_const.prodMk continuous_id')
  obtain ⟨Q,b,v,w,r⟩ := p.path o row (fun t => m (1,t)) (d 0) (l 1).symm
  have j := p.same_end o c b d v a m e (fun t => (w t).symm) l r₀ r.symm
  refine ⟨⟨⟨Q,b⟩,r,j.symm⟩,fun t => ⟨v t,?_⟩⟩
  change P (Q t) ∈ B
  rw [w]
  exact f t

end MandelbrotArea.Periods.Renorm.Coverage.Surface
