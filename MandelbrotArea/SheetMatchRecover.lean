module

public import MandelbrotArea.SheetMatchUnique

/-!
# Recovering the physical sheet from the first tip track
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}
  {G R g : ℂ → ℂ} {v w χ : C(I,ℂ)} {F H : I × I → ℂ}

/-- The lifted track identifies one point of the two sheets after
the deck change. Uniqueness on the disk gives the full identification. -/
public theorem PhysicalSheet.recover (c : Cycles m x P) (e : S.marks = labels m x)
    (a : PhysicalSheet S (P ∘ quad x)^[j] G) (b : PhysicalSheet S (P ∘ quad x)^[j] R)
    (d : ClosedDeck S.proj g) (h : TipLift S F v H) (k : w 0 ∈ disk)
    (l : H (1,0) = g (w 0))
    (p : χ 0 = G (v 0)) (q : χ 1 = R (w 0))
    (u : ∀ t, (P ∘ quad x)^[j] (χ t) = F (t,0)) : EqOn (G ∘ g) R disk := by
  apply PhysicalSheet.unique c e (a.predeck d) b k
  rw [comp_apply,← l,PhysicalSheet.track c e a h p u,q]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
