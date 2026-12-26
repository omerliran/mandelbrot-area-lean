module

public import MandelbrotArea.OmitBandBasic

/-!
# Reindexing a complete family of physical sheets under strip translation
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Λ : Type} {Idx : Type} {S : Layout Idx} {i : Idx} {r : ℝ}
  {Q : ℂ → ℂ} {a₀ : ℂ}

public theorem permutes_of_complete {U : Λ → ℂ → ℂ}
    (m : ∀ l, FromMark Q (U l) (S.side i) r a₀)
    (p : ∀ G, FromMark Q G (S.side i) r a₀ → ∃ l, EqOn (U l) G disk) :
    PermutesSheets (fun l => U l ∘ (S.side i).lift) (S.width i) := by
  intro l n
  obtain ⟨g,d,a,c⟩ := S.translation i (-n)
  have fixed : (S.side i).move d = S.side i := Side.arc_ext a
  obtain ⟨k,e⟩ := p _ ((m l).predeck d fixed)
  refine ⟨k,fun z hz => ?_⟩
  rw [Complex.ofReal_mul,Complex.ofReal_intCast]
  have b := band_translate hz n (S.width i)
  have u := (S.side i).into b
  refine (e u).trans (congrArg (U l) ?_)
  have t := c _ u
  rw [(S.side i).placed b,Int.cast_neg,neg_mul,add_neg_cancel_right] at t
  exact (S.side i).orient.chart.injOn (d.map.bij.mapsTo u) ((S.side i).into hz)
    (t.trans ((S.side i).placed hz).symm)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
