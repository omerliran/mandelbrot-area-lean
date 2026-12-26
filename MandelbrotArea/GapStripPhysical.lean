module

public import MandelbrotArea.GapStripBasic

/-!
# Physical containment and projection bounds for a closed gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {a b x : ℂ} {M : Set ℂ} {D : ℂ → Set ℂ} {s α β : ℝ} {J₀ : Set ℝ}
  {m k : ℕ} {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {s₀ : ℝ} {G : ℕ → ℂ → ℂ}
  {B A : Layout (Fin (m+1))}

public theorem DiskGap.arc_physical (g : DiskGap M D (E.leaf s) α β a b)
    (c : ContinuousOn (E.leaf s) (Icc 0 1)) (p : s ∈ E.baseInterval) (q : s ∈ J₀)
    (t : I) : g.arc c t ∈ E.physical J₀ :=
  Passage.leaf_physical p q
    (Icc_subset_Icc g.left.time.1 g.right.time.2 (leafTime_closed g.lt.le t))

public theorem SignedLayout.arc_ball [Fintype (Lane A)] (w : SignedLayout A B x P ψ φ s₀ G k)
    {l : Lane A} (g : DiskGap M D (l.rep.leaf s) α β a b)
    (c : ContinuousOn (l.rep.leaf s) (Icc 0 1)) (p : s ∈ l.rep.baseInterval)
    (t : I) : (quad x)^[8*(m+1)] (g.arc c t) ∈ ball 0 w.radius :=
  w.aux.boxes l (l.rep.physical_sub l.rep.baseInterval (g.arc_physical c p p t))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
