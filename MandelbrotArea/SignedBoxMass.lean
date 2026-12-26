module

public import MandelbrotArea.SignedBoxBasic

/-!
# Removing finitely many verticals preserves transverse mass
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {Z : Set ℂ}

public theorem Layout.trimmed_mass (S : Layout Idx) [Fintype (Lane S)]
    (k : Z.Finite) (p : (ℝ → ℂ) → Prop) :
    S.trimmedMass Z p = S.transverse p := by
  unfold trimmedMass transverse
  refine Finset.sum_congr rfl fun l _ => ?_
  apply measureReal_congr
  filter_upwards [(l.rep.trimmed_loss k).countable.ae_notMem volume] with s hs
  apply propext
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  by_contra n
  exact hs ⟨h.1, n⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
