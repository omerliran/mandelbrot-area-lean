module

public import MandelbrotArea.StripAnchorBasic

/-!
# Joining a path endpoint to a point on its one-sided tail
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {W T : Set ℂ} {L : I → ℂ}

private theorem tail_join {a b : I} (c : Continuous L) (p : a ≤ b)
    (h : MapsTo L (Icc a b) W) : JoinedIn W (L a) (L b) :=
  ⟨(timePart a b).map c,fun t => h (timePart_mem p t)⟩

public theorem tail_join_zero (c : Continuous L) (e : L 0 ∈ W)
    (u : ∀ᶠ t in 𝓝[>] (0:I), L t ∈ W ∧ L t ∈ T) :
    ∃ z ∈ T, JoinedIn W (L 0) z := by
  obtain ⟨b,p,h⟩ := (nhdsGT_basis_Ioc_of_exists_gt
    ⟨1,show (0:I) < 1 from zero_lt_one⟩).eventually_iff.mp u
  refine ⟨L b,(h ⟨p,le_rfl⟩).2,tail_join c p.le ?_⟩
  intro t i
  rcases i.1.eq_or_lt with rfl | j
  · exact e
  exact (h ⟨j,i.2⟩).1

public theorem tail_join_one (c : Continuous L) (e : L 1 ∈ W)
    (u : ∀ᶠ t in 𝓝[<] (1:I), L t ∈ W ∧ L t ∈ T) :
    ∃ z ∈ T, JoinedIn W (L 1) z := by
  obtain ⟨a,p,h⟩ := (nhdsLT_basis_Ico_of_exists_lt
    ⟨0,show (0:I) < 1 from zero_lt_one⟩).eventually_iff.mp u
  refine ⟨L a,(h ⟨le_rfl,p⟩).2,(tail_join c p.le ?_).symm⟩
  intro t i
  rcases i.2.eq_or_lt with rfl | j
  · exact e
  exact (h ⟨i.1,j⟩).1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
