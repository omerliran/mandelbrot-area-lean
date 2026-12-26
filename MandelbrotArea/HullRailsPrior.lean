module

public import MandelbrotArea.HullRailsBasic

/-!
# Hull avoidance along both rails before their terminal contacts
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {a b u v : ℝ} {K T : Set ℂ} {x : ℂ} {F G P : ℂ → ℂ} {n : ℕ}

public theorem Flanks.before (h : Flanks E G J T a b u v)
    (d : Recovered x n P (E.physical J) G F) (m : J ⊆ E.baseInterval)
    (k : IsClosed K) (f : Disjoint (E.shortRails G a b u v) K)
    (l : E.foot G a ∉ Envelope.solid K) (r : E.foot G b ∉ Envelope.solid K) :
    Disjoint (E.shortRails G a b u v) (Envelope.solid K) := by
  have prior {s t : ℝ} (i : s ∈ J) (j : t ∈ Ioc (0:ℝ) 1)
      (off : Disjoint (E.rise G s '' Ico 0 t) K) (out : E.foot G s ∉ Envelope.solid K) :
      Disjoint (E.rise G s '' Ico 0 t) (Envelope.solid K) := by
    have c := (d.rise_cont (m i) i).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right j.2))
    exact outside_of_connected k (isPreconnected_Ico.image _ c) off ⟨0,⟨le_rfl,j.1⟩,rfl⟩ out
  obtain ⟨i,j⟩ := disjoint_union_left.mp f
  exact disjoint_union_left.mpr ⟨prior h.left h.first i l,prior h.right h.last j r⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
